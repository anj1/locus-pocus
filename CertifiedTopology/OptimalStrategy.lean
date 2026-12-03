module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic

@[expose] public section

namespace CertifiedTopology.OptimalStrategy

/-- A ternary observation has one continuation for each sign. An impossible
    region incurs no output cost. -/
inductive Tree (Q L : Type) where
  | unreachable
  | emit (leaf : L)
  | ask (test : Q) (below on above : Tree Q L)

variable {Q L R : Type}

def Tree.height : Tree Q L → ℕ
  | .unreachable | .emit _ => 0
  | .ask _ a b c => 1 + max a.height (max b.height c.height)

def Tree.outputs : Tree Q L → List L
  | .unreachable => []
  | .emit l => [l]
  | .ask _ a b c => a.outputs ++ b.outputs ++ c.outputs

/-- Applies even when the available sign tests are arbitrary functions of the
    input. Every pairwise incompatible output requirement needs its own leaf. -/
theorem Tree.output_bound (tree : Tree Q L) : tree.outputs.length ≤ 3 ^ tree.height := by
  induction tree with
  | unreachable => simp [outputs, height]
  | emit l => simp [outputs, height]
  | ask q a b c ha hb hc =>
    let m := max a.height (max b.height c.height)
    have lift (h : ℕ) (hh : h ≤ m) : 3^h ≤ 3^m :=
      Nat.pow_le_pow_right (by decide) hh
    have aBound := ha.trans (lift _ (le_max_left ..))
    have bBound := hb.trans (lift _ ((le_max_left ..).trans (le_max_right ..)))
    have cBound := hc.trans (lift _ ((le_max_right ..).trans (le_max_right ..)))
    change _ ≤ 3 ^ (1 + m)
    rw [Nat.add_comm, pow_succ]
    simp only [outputs, List.length_append]
    omega

/-- Distinguishable parameter samples bound the depth of every ternary tree,
    independent of its vocabulary of observations or its search procedure. -/
theorem Tree.distinguishable_bound {n : ℕ} (tree : Tree Q L) (accepts : Fin n → L → Prop)
    (covers : ∀ i, ∃ l ∈ tree.outputs, accepts i l)
    (incompatible : ∀ i j l, accepts i l → accepts j l → i = j) :
    n ≤ 3 ^ tree.height := by
  classical
  have indexed (i : Fin n) : ∃ k : Fin tree.outputs.length, accepts i (tree.outputs.get k) := by
    obtain ⟨l, hl, valid⟩ := covers i
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hl
    exact ⟨k, valid⟩
  choose index correct using indexed
  have inj : Function.Injective index := by
    intro i j e
    exact incompatible i j _ (correct i) (e ▸ correct j)
  exact (show n ≤ tree.outputs.length by simpa using Fintype.card_le_of_injective index inj).trans
    tree.output_bound

structure Problem (Q L R : Type) where
  tests : List Q
  leaves : List L
  empty : R → Bool
  covers : R → L → Bool
  below : R → Q → R
  on : R → Q → R
  above : R → Q → R
  testCost : Q → ℕ
  emitCost : L → ℕ

def Problem.cost (P : Problem Q L R) : Tree Q L → ℕ
  | .unreachable => 0
  | .emit l => P.emitCost l
  | .ask q a b c => P.testCost q + max (P.cost a) (max (P.cost b) (P.cost c))

def Tree.run (observe : Q → Ordering) : Tree Q L → Option L
  | .unreachable => none
  | .emit l => some l
  | .ask q a b c =>
    match observe q with
    | .lt => a.run observe
    | .eq => b.run observe
    | .gt => c.run observe

/-- Cost incurred on a single run, including the instruction that emits the output. -/
def Tree.runCost (testCost : Q → ℕ) (emitCost : L → ℕ) (observe : Q → Ordering) :
    Tree Q L → ℕ
  | .unreachable => 0
  | .emit l => emitCost l
  | .ask q a b c => testCost q + match observe q with
    | .lt => a.runCost testCost emitCost observe
    | .eq => b.runCost testCost emitCost observe
    | .gt => c.runCost testCost emitCost observe

theorem Tree.runCost_le (P : Problem Q L R) (obs : Q → Ordering) (tree : Tree Q L) :
    tree.runCost P.testCost P.emitCost obs ≤ P.cost tree := by
  induction tree with
  | unreachable | emit => exact le_rfl
  | ask q a b c ha hb hc =>
    simp only [runCost, Problem.cost]
    cases obs q <;> dsimp only <;> omega

/-- Remove tests answered on the path from the root. The available list is
    kept without duplicates by the caller to spend one observation per test. -/
def Tree.compress [DecidableEq Q] (available : List Q) (fixed : Q → Ordering) :
    Tree Q L → Tree Q L
  | .unreachable => .unreachable
  | .emit l => .emit l
  | .ask q a b c =>
    if q ∈ available then
      .ask q (a.compress (available.erase q) (Function.update fixed q .lt))
        (b.compress (available.erase q) (Function.update fixed q .eq))
        (c.compress (available.erase q) (Function.update fixed q .gt))
    else match fixed q with
      | .lt => a.compress available fixed
      | .eq => b.compress available fixed
      | .gt => c.compress available fixed

theorem Tree.compress_height [DecidableEq Q] (tree : Tree Q L) (qs : List Q) (fixed : Q → Ordering) :
    (tree.compress qs fixed).height ≤ qs.length := by
  induction tree generalizing qs fixed with
  | unreachable | emit => simp [compress, height]
  | ask q a b c ha hb hc =>
    rw [compress]
    split
    · rename_i mem
      have shorter := List.length_erase_of_mem mem
      have nonzero : qs.length ≠ 0 := List.length_pos_iff.mpr (List.ne_nil_of_mem mem) |>.ne'
      simp only [height]
      specialize ha (qs.erase q) (Function.update fixed q .lt)
      specialize hb (qs.erase q) (Function.update fixed q .eq)
      specialize hc (qs.erase q) (Function.update fixed q .gt)
      omega
    · split <;> first | apply ha | apply hb | apply hc

theorem Tree.compress_cost [DecidableEq Q] (P : Problem Q L R) (tree : Tree Q L)
    (qs : List Q) (fixed : Q → Ordering) : P.cost (tree.compress qs fixed) ≤ P.cost tree := by
  induction tree generalizing qs fixed with
  | unreachable | emit => exact le_rfl
  | ask q a b c ha hb hc =>
    simp only [compress, Problem.cost]
    split
    · exact Nat.add_le_add_left (max_le_max (ha _ _) (max_le_max (hb _ _) (hc _ _))) _
    · split
      · exact (ha qs fixed).trans (by omega)
      · exact (hb qs fixed).trans (by omega)
      · exact (hc qs fixed).trans (by omega)

def Tree.uses (test : Q → Prop) (leaf : L → Prop) : Tree Q L → Prop
  | .unreachable => True
  | .emit l => leaf l
  | .ask q a b c => test q ∧ a.uses test leaf ∧ b.uses test leaf ∧ c.uses test leaf

theorem Tree.run_mem {test : Q → Prop} {leaf : L → Prop} (tree : Tree Q L)
    (used : tree.uses test leaf) (obs : Q → Ordering) {l : L} (found : tree.run obs = some l) : leaf l := by
  induction tree with
  | unreachable => contradiction
  | emit k => cases found; exact used
  | ask q a b c ha hb hc =>
    cases h : obs q <;> simp only [run, h] at found
    · exact ha used.2.1 found
    · exact hb used.2.2.1 found
    · exact hc used.2.2.2 found

theorem Tree.run_congr {test : Q → Prop} {leaf : L → Prop} (tree : Tree Q L)
    (used : tree.uses test leaf) (testCost : Q → ℕ) (emitCost : L → ℕ)
    (f g : Q → Ordering) (agree : ∀ q, test q → f q = g q) :
    tree.run f = tree.run g ∧ tree.runCost testCost emitCost f = tree.runCost testCost emitCost g := by
  induction tree with
  | unreachable | emit => exact ⟨rfl,rfl⟩
  | ask q a b c ha hb hc =>
    cases h : g q <;> simp only [run, runCost, agree q used.1, h, Nat.add_right_inj]
    · exact ha used.2.1
    · exact hb used.2.2.1
    · exact hc used.2.2.2

/-- Any bound on actual runs becomes a structural cost bound after discarding
    impossible sign histories. Competitors may contain arbitrarily expensive
    behavior on sign histories that no input realizes. -/
theorem Tree.exists_pruned {A : Type} (P : Problem Q L R)
    (obs : A → Q → Ordering) (tree : Tree Q L) (region : Set A) (bound : ℕ)
    (used : tree.uses (· ∈ P.tests) (· ∈ P.leaves))
    (charges : ∀ a ∈ region, tree.runCost P.testCost P.emitCost (obs a) ≤ bound) :
    ∃ small : Tree Q L, small.uses (· ∈ P.tests) (· ∈ P.leaves) ∧ P.cost small ≤ bound ∧
      ∀ a ∈ region, small.run (obs a) = tree.run (obs a) := by
  induction tree generalizing region bound with
  | unreachable => exact ⟨.unreachable, used, Nat.zero_le _, fun _ _ => rfl⟩
  | emit l =>
    by_cases h : region.Nonempty
    · obtain ⟨a,ha⟩ := h
      exact ⟨.emit l, used, charges a ha, fun _ _ => rfl⟩
    · exact ⟨.unreachable, trivial, Nat.zero_le _, fun a ha => (h ⟨a,ha⟩).elim⟩
  | ask q lo eq hi il ie ih =>
    by_cases nonempty : region.Nonempty
    · obtain ⟨w,hw⟩ := nonempty
      have budget := charges w hw
      simp only [runCost] at budget
      have affordable : P.testCost q ≤ bound := by omega
      let branch (o : Ordering) := {a | a ∈ region ∧ obs a q = o}
      have child {o} (a) (ha : a ∈ branch o) := charges a ha.1
      obtain ⟨l,ul,bl,rl⟩ := il (branch .lt) (bound - P.testCost q) used.2.1 (by
        intro a ha
        have h := child a ha
        simp only [runCost, ha.2] at h
        omega)
      obtain ⟨e,ue,be,re⟩ := ie (branch .eq) (bound - P.testCost q) used.2.2.1 (by
        intro a ha
        have h := child a ha
        simp only [runCost, ha.2] at h
        omega)
      obtain ⟨g,ug,bg,rg⟩ := ih (branch .gt) (bound - P.testCost q) used.2.2.2 (by
        intro a ha
        have h := child a ha
        simp only [runCost, ha.2] at h
        omega)
      refine ⟨.ask q l e g, ⟨used.1,ul,ue,ug⟩, ?_, fun a ha => ?_⟩
      · simp only [Problem.cost]
        omega
      · cases h : obs a q <;> simp only [run, h]
        · exact rl a ⟨ha,h⟩
        · exact re a ⟨ha,h⟩
        · exact rg a ⟨ha,h⟩
    · exact ⟨.unreachable, trivial, Nat.zero_le _, fun a ha => (nonempty ⟨a,ha⟩).elim⟩

theorem Tree.compress_uses [DecidableEq Q] {test : Q → Prop} {leaf : L → Prop}
    (tree : Tree Q L) (qs : List Q) (fixed : Q → Ordering) (used : tree.uses test leaf) :
    (tree.compress qs fixed).uses test leaf := by
  induction tree generalizing qs fixed with
  | unreachable | emit => exact used
  | ask q a b c ha hb hc =>
    obtain ⟨hq,ua,ub,uc⟩ := used
    rw [compress]
    split
    · exact ⟨hq, ha _ _ ua, hb _ _ ub, hc _ _ uc⟩
    · split <;> first | exact ha _ _ ua | exact hb _ _ ub | exact hc _ _ uc

theorem Tree.compress_run [DecidableEq Q] (tree : Tree Q L) (qs : List Q)
    (fixed observe : Q → Ordering) {test : Q → Prop} {leaf : L → Prop}
    (used : tree.uses test leaf) (known : ∀ q, test q → q ∉ qs → fixed q = observe q) :
    (tree.compress qs fixed).run observe = tree.run observe := by
  induction tree generalizing qs fixed with
  | unreachable | emit => rfl
  | ask q a b c ha hb hc =>
    obtain ⟨hq,ua,ub,uc⟩ := used
    rw [compress]
    split
    · have next (k : Q) (hk : test k) (missing : k ∉ qs.erase q) :
          Function.update fixed q (observe q) k = observe k := by
        by_cases e : k = q
        · simp [e]
        · rw [Function.update_of_ne e]
          exact known k hk (fun mem => missing ((List.mem_erase_of_ne e).mpr mem))
      cases e : observe q <;> simp only [run, e] <;> rw [e] at next
      · exact ha _ _ ua next
      · exact hb _ _ ub next
      · exact hc _ _ uc next
    · rename_i missing
      have eq := known q hq missing
      simp only [eq, run]
      cases observe q <;> first | exact ha _ _ ua known | exact hb _ _ ub known | exact hc _ _ uc known

/-- Competitors can choose any listed test or leaf at each branch. -/
inductive Admissible (P : Problem Q L R) : ℕ → R → Tree Q L → Prop where
  | dead {d r} (h : P.empty r = true) : Admissible P d r .unreachable
  | emit {d r l} (hl : l ∈ P.leaves) (hc : P.covers r l = true) : Admissible P d r (.emit l)
  | ask {d r q a b c} (hq : q ∈ P.tests)
      (ha : Admissible P d (P.below r q) a) (hb : Admissible P d (P.on r q) b)
      (hc : Admissible P d (P.above r q) c) : Admissible P (d+1) r (.ask q a b c)

theorem Admissible.uses {P : Problem Q L R} {d r tree} (h : Admissible P d r tree) :
    tree.uses (· ∈ P.tests) (· ∈ P.leaves) := by
  induction h with
  | dead => trivial
  | emit mem _ => exact mem
  | ask mem _ _ _ a b c => exact ⟨mem,a,b,c⟩

theorem Admissible.height_bound {P : Problem Q L R} {d r tree}
    (h : Admissible P d r tree) : tree.height ≤ d := by
  induction h with
  | dead | emit => exact Nat.zero_le _
  | ask _ _ _ _ ha hb hc => simp only [Tree.height]; omega

theorem Admissible.cost_bound {P : Problem Q L R} {d r tree} {testMax emitMax : ℕ}
    (h : Admissible P d r tree) (tests : ∀ q ∈ P.tests, P.testCost q ≤ testMax)
    (leaves : ∀ l ∈ P.leaves, P.emitCost l ≤ emitMax) :
    P.cost tree ≤ d * testMax + emitMax := by
  induction h with
  | dead => simp [Problem.cost]
  | emit hl _ => exact (leaves _ hl).trans (by omega)
  | ask hq _ _ _ ha hb hc =>
    simp only [Problem.cost, Nat.add_mul, one_mul]
    have := tests _ hq
    omega

/-- Returning none proves that there is no admissible competitor. -/
structure Minimum {T : Type} (w : T → ℕ) (A : T → Prop) where
  result : Option T
  sound : ∀ t, result = some t → A t
  optimal : ∀ t, A t → ∃ b, result = some b ∧ w b ≤ w t
  /-- Calls to the region emptiness and leaf coverage decision procedures. -/
  decisions : ℕ := 0

namespace Minimum

variable {T I : Type} {w : T → ℕ} {A B : T → Prop}

def noneOf (h : ∀ t, ¬A t) : Minimum w A :=
  ⟨none, by simp, fun t ht => (h t ht).elim, 0⟩

def single (a : T) (ha : A a) (unique : ∀ t, A t → t = a) : Minimum w A :=
  ⟨some a, by rintro t ⟨⟩; exact ha, fun t ht => ⟨a, rfl, (unique t ht) ▸ le_rfl⟩, 0⟩

def chooseResult (m : Minimum w A) (n : Minimum w B) : Minimum w (fun t => A t ∨ B t) := by
  match hm : m.result, hn : n.result with
  | none, none =>
    exact noneOf fun t h => by
      rcases h with ha | hb
      · obtain ⟨_, eq, _⟩ := m.optimal t ha; simp_all
      · obtain ⟨_, eq, _⟩ := n.optimal t hb; simp_all
  | some a, none =>
    refine ⟨some a, by rintro _ ⟨⟩; exact Or.inl (m.sound _ hm), ?_, 0⟩
    rintro t (ha | hb)
    · simpa [hm] using m.optimal t ha
    · obtain ⟨_, eq, _⟩ := n.optimal t hb; simp_all
  | none, some b =>
    refine ⟨some b, by rintro _ ⟨⟩; exact Or.inr (n.sound _ hn), ?_, 0⟩
    rintro t (ha | hb)
    · obtain ⟨_, eq, _⟩ := m.optimal t ha; simp_all
    · simpa [hn] using n.optimal t hb
  | some a, some b =>
    let best := if w a ≤ w b then a else b
    refine ⟨some best, ?_, ?_, 0⟩
    · rintro _ ⟨⟩
      dsimp [best]
      split
      · exact Or.inl (m.sound _ hm)
      · exact Or.inr (n.sound _ hn)
    · intro t h
      refine ⟨best, rfl, ?_⟩
      rcases h with ha | hb
      · have bound : w a ≤ w t := by simpa [hm] using m.optimal t ha
        dsimp [best]; split <;> omega
      · have bound : w b ≤ w t := by simpa [hn] using n.optimal t hb
        dsimp [best]; split <;> omega

def choose (m : Minimum w A) (n : Minimum w B) : Minimum w (fun t => A t ∨ B t) :=
  { chooseResult m n with decisions := m.decisions + n.decisions }

/-- Charge the Boolean decision on either outcome, including rejection. -/
def query (b : Bool) (yes : b = true → Minimum w A) (no : ¬b = true → Minimum w A) : Minimum w A :=
  let res := if h : b = true then yes h else no h
  { res with decisions := 1 + res.decisions }

def transport (m : Minimum w A) (h : ∀ t, A t ↔ B t) : Minimum w B :=
  ⟨m.result, fun t ht => (h t).mp (m.sound t ht), fun t ht => m.optimal t ((h t).mpr ht), m.decisions⟩

def among {F : I → T → Prop} (offer : ∀ i, Minimum w (F i)) :
    (items : List I) → Minimum w (fun t => ∃ i ∈ items, F i t)
  | [] => noneOf (by simp)
  | i :: rest => ((offer i).choose (among offer rest)).transport (by simp)

theorem among_decisions {F : I → T → Prop} (offer : ∀ i, Minimum w (F i)) (items : List I) :
    (among offer items).decisions = (items.map fun i => (offer i).decisions).sum := by
  induction items with
  | nil => rfl
  | cons i items ih => exact congrArg ((offer i).decisions + ·) ih

end Minimum

variable (P : Problem Q L R)

def terminals (r : R) : Minimum P.cost (fun t =>
    (P.empty r = true ∧ t = .unreachable) ∨
    ∃ l ∈ P.leaves, P.covers r l = true ∧ t = .emit l) :=
  let dead : Minimum P.cost (fun t => P.empty r = true ∧ t = .unreachable) :=
    Minimum.query (P.empty r) (fun h => .single _ ⟨h, rfl⟩ (fun _ ht => ht.2))
      (fun h => .noneOf (by simp [h]))
  dead.choose <| Minimum.among (w := P.cost) (F := fun l t => P.covers r l = true ∧ t = .emit l)
    (fun l => Minimum.query (P.covers r l) (fun h => .single _ ⟨h, rfl⟩ (fun _ ht => ht.2))
      (fun h => .noneOf (by simp [h]))) P.leaves

theorem terminals_decisions (r : R) : (terminals P r).decisions = 1 + P.leaves.length := by
  simp only [terminals, Minimum.choose, Minimum.among_decisions]
  simp [Minimum.query, apply_dite (fun m => Minimum.decisions m), Minimum.single, Minimum.noneOf]

def forkResult {d : ℕ} (r : R) (q : Q)
    (ma : Minimum P.cost (Admissible P d (P.below r q)))
    (mb : Minimum P.cost (Admissible P d (P.on r q)))
    (mc : Minimum P.cost (Admissible P d (P.above r q))) :
    Minimum P.cost (fun t => ∃ a b c, t = .ask q a b c ∧
      Admissible P d (P.below r q) a ∧ Admissible P d (P.on r q) b ∧
      Admissible P d (P.above r q) c) := by
  match ha : ma.result, hb : mb.result, hc : mc.result with
  | some a, some b, some c =>
    refine ⟨some (.ask q a b c), ?_, ?_, 0⟩
    · rintro _ ⟨⟩
      exact ⟨a, b, c, rfl, ma.sound _ ha, mb.sound _ hb, mc.sound _ hc⟩
    · rintro _ ⟨u, v, z, rfl, hu, hv, hz⟩
      have au : P.cost a ≤ P.cost u := by simpa [ha] using ma.optimal u hu
      have bv : P.cost b ≤ P.cost v := by simpa [hb] using mb.optimal v hv
      have cz : P.cost c ≤ P.cost z := by simpa [hc] using mc.optimal z hz
      exact ⟨_, rfl, Nat.add_le_add_left (max_le_max au (max_le_max bv cz)) _⟩
  | none, _, _ =>
    exact .noneOf (by rintro _ ⟨a, b, c, _, h, _⟩; simpa [ha] using ma.optimal a h)
  | some _, none, _ =>
    exact .noneOf (by rintro _ ⟨a, b, c, _, _, h, _⟩; simpa [hb] using mb.optimal b h)
  | some _, some _, none =>
    exact .noneOf (by rintro _ ⟨a, b, c, _, _, _, h⟩; simpa [hc] using mc.optimal c h)

def fork {d : ℕ} (r : R) (q : Q)
    (ma : Minimum P.cost (Admissible P d (P.below r q)))
    (mb : Minimum P.cost (Admissible P d (P.on r q)))
    (mc : Minimum P.cost (Admissible P d (P.above r q))) :=
  { forkResult P r q ma mb mc with decisions := ma.decisions + mb.decisions + mc.decisions }

/-- Minimax synthesis with a depth limit. Each subproblem keeps a cheapest
    tree; assembling a parent never enumerates triples of competing subtrees. -/
def synthesize : (depth : ℕ) → (r : R) → Minimum P.cost (Admissible P depth r)
  | 0, r => (terminals P r).transport (by
      intro t
      constructor
      · rintro (⟨h, rfl⟩ | ⟨l, hl, h, rfl⟩)
        · exact .dead h
        · exact .emit hl h
      · intro h; cases h <;> grind)
  | d+1, r =>
    ((terminals P r).choose <| Minimum.among (fun q => fork P r q
      (synthesize d (P.below r q)) (synthesize d (P.on r q)) (synthesize d (P.above r q))) P.tests
    ).transport (by
      intro t
      constructor
      · rintro ((⟨h, rfl⟩ | ⟨l, hl, h, rfl⟩) | ⟨q, hq, a, b, c, rfl, ha, hb, hc⟩)
        · exact .dead h
        · exact .emit hl h
        · exact .ask hq ha hb hc
      · intro h; cases h <;> grind)

/-- One region at depth zero. Each extra level can visit three successor
    regions per candidate polynomial test. -/
def regionVisits (tests : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => 1 + (3 * tests) * regionVisits tests d

theorem synthesize_decisions (d : ℕ) (r : R) :
    (synthesize P d r).decisions = (1 + P.leaves.length) * regionVisits P.tests.length d := by
  induction d generalizing r with
  | zero => simpa [synthesize, Minimum.transport, regionVisits] using terminals_decisions P r
  | succ d ih =>
    simp only [synthesize, Minimum.transport, Minimum.choose, Minimum.among_decisions, fork, ih,
      terminals_decisions, regionVisits, List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    ring

end CertifiedTopology.OptimalStrategy
