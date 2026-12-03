module

public import CertifiedTopology.RealizationRegion
public import CertifiedTopology.SignDetermination
public import CertifiedTopology.OptimalStrategy

@[expose] public section

namespace CertifiedTopology.SimplicialConstruction

open CADDecision ExecutableIsolation RealizationRegion

/-- Faces are presented by generators; all their subsets are understood.
    The marked generators specify the subcomplex removed at infinity. -/
structure Pair (v : ℕ) where
  faces : List (Finset (Fin v))
  marked : List (Finset (Fin v))
  subcomplex : ∀ f ∈ marked, ∃ g ∈ faces, f ⊆ g

variable {v p t : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def simplex (f : Finset (Fin v)) : Set (RealizationRegion.Point v) :=
  {x | (∑ i, x i) = 1 ∧ ∀ i, 0 ≤ x i ∧ (i ∉ f → x i = 0)}

def space (fs : List (Finset (Fin v))) : Set (RealizationRegion.Point v) :=
  {x | ∃ f ∈ fs, x ∈ simplex f}

def Pair.realization (P : Pair v) : Set (RealizationRegion.Point v) := space P.faces \ space P.marked

theorem Pair.marked_subset (P : Pair v) : space P.marked ⊆ space P.faces := by
  rintro x ⟨f, hf, total, support⟩
  obtain ⟨g, hg, sub⟩ := P.subcomplex f hf
  exact ⟨g, hg, total, fun i => ⟨(support i).1, fun hi => (support i).2 (hi ∘ @sub i)⟩⟩

def simplexFormula (f : Finset (Fin v)) : SignFormula K v :=
  .and (.atom ((∑ i : Fin v, Multi.coordinate i) - 1) .on)
    (.all <| (List.finRange v).map fun i =>
      if i ∈ f then .not (.atom (Multi.coordinate i) .below)
      else .atom (Multi.coordinate i) .on)

theorem simplexFormula_correct (model : RealModel K) (f : Finset (Fin v)) (x : RealizationRegion.Point v) :
    (simplexFormula (K := K) f).holds model x ↔ x ∈ simplex f := by
  simp only [simplexFormula, SignFormula.holds, SignFormula.all_correct, List.forall_mem_map,
    List.mem_finRange, true_implies, map_sub, map_sum, map_one, Multi.eval_coordinate,
    side_on, sub_eq_zero, simplex, Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  split <;> rename_i hi <;> simp [SignFormula.holds, side_below, side_on, hi]; grind

def spaceFormula : List (Finset (Fin v)) → SignFormula K v
  | [] => .truth false
  | f :: fs => .or (simplexFormula f) (spaceFormula fs)

theorem spaceFormula_correct (model : RealModel K) (fs : List (Finset (Fin v))) (x : RealizationRegion.Point v) :
    (spaceFormula (K := K) fs).holds model x ↔ x ∈ space fs := by
  induction fs with
  | nil => simp [spaceFormula, SignFormula.holds, space]
  | cons f fs ih =>
    simp [spaceFormula, SignFormula.holds, simplexFormula_correct, ih, space]

def Pair.source (P : Pair v) (p : ℕ) : Prenex K (p+v) :=
  (.matrix ((spaceFormula P.faces).and (.not (spaceFormula P.marked))) : Prenex K v).rename
    (Fin.natAdd p)

theorem Pair.fiber_source (model : RealModel K) (P : Pair v) (a : RealizationRegion.Point p) :
    fiber model (P.source p) a = P.realization := by
  ext x
  change ((P.source p).holds model (Fin.append a x)) ↔ _
  rw [Pair.source, Prenex.rename_correct]
  have eq : Fin.append a x ∘ Fin.natAdd p = x := by funext i; simp
  rw [eq]
  exact and_congr (spaceFormula_correct model P.faces x)
    (not_congr (spaceFormula_correct model P.marked x))

/-- The same parameter tuple is shared by the two factors. -/
def productGraph (P : Pair v) (image : Prenex K (p+t)) : Prenex K (p+(v+t)) :=
  let params := Fin.castAdd (v+t)
  let source := (P.source p).rename (Fin.append params (Fin.natAdd p ∘ Fin.castAdd t))
  let range := image.rename (Fin.append params (Fin.natAdd p ∘ Fin.natAdd v))
  source.both range

theorem productGraph_correct (model : RealModel K) (P : Pair v) (image : Prenex K (p+t))
    (a : RealizationRegion.Point p) (x : RealizationRegion.Point v) (y : RealizationRegion.Point t) :
    relation model (productGraph P image) a x y ↔ x ∈ P.realization ∧ y ∈ fiber model image a := by
  unfold relation productGraph
  rw [Prenex.both_correct, Prenex.rename_correct, Prenex.rename_correct]
  have reindex {m : ℕ} (ix : Fin m → Fin (v+t)) :
      Fin.append a (Fin.append x y) ∘ Fin.append (Fin.castAdd (v+t)) (Fin.natAdd p ∘ ix) =
      Fin.append a (Fin.append x y ∘ ix) := by
    funext j
    cases j using Fin.addCases <;> simp [Function.comp_def]
  simp only [reindex]
  have left : Fin.append x y ∘ Fin.castAdd t = x := by funext i; simp
  have right : Fin.append x y ∘ Fin.natAdd v = y := by funext i; simp
  rw [left, right, ← P.fiber_source model a]
  rfl

def Pair.hasPoint (P : Pair v) : Bool :=
  Prenex.decideSentence RealModel.rational (RealizationRegion.hasPoint (P.source 0))

def Pair.atMostOne (P : Pair v) : Bool :=
  Prenex.decideSentence RealModel.rational (RealizationRegion.atMostOne (P.source 0))

theorem Pair.hasPoint_correct (P : Pair v) : P.hasPoint = true ↔ P.realization.Nonempty := by
  rw [Pair.hasPoint, Prenex.decideSentence_correct, RealizationRegion.hasPoint_correct, P.fiber_source]

theorem Pair.atMostOne_correct (P : Pair v) : P.atMostOne = true ↔ P.realization.Subsingleton := by
  rw [Pair.atMostOne, Prenex.decideSentence_correct, RealizationRegion.atMostOne_correct, P.fiber_source]

def productValidity (P : Pair v) (image target : Prenex K (p+t)) : Prenex K p :=
  if P.hasPoint then
    if P.atMostOne then
      (RealizationRegion.hasPoint target).both
        ((RealizationRegion.atMostOne target).both (equalFibers image target))
    else .matrix (.truth false)
  else (RealizationRegion.hasPoint target).neg

theorem productValidity_correct (model : RealModel K) (P : Pair v) (image target : Prenex K (p+t))
    (a : RealizationRegion.Point p) :
    (productValidity P image target).holds model a ↔
      ∃ h : P.realization ≃ₜ fiber model target a, IsGraph h (relation model (productGraph P image) a) := by
  have prod : relation model (productGraph P image) a =
      fun x y => x ∈ P.realization ∧ y ∈ fiber model image a :=
    funext fun x => funext fun y => propext (productGraph_correct model P image a x y)
  rw [prod, product_graph_iff]
  rw [← P.hasPoint_correct, ← P.atMostOne_correct]
  unfold productValidity
  split
  · split <;> simp_all [Prenex.both_correct, hasPoint_correct, atMostOne_correct,
      equalFibers_correct, Prenex.holds, SignFormula.holds]
  · simp_all [Prenex.neg_correct, hasPoint_correct]

/-- One output instruction for all parameter values in its validity region.
    Its graph is a symbolic formula in parameters, barycentric and ambient coordinates. -/
structure Construction (K : Type) [Field K] [LinearOrder K] (p t : ℕ) where
  vertices : ℕ
  pair : Pair vertices
  graph : Prenex K (p+(vertices+t))
  /-- Retain the factors when the graph was built as a Cartesian product. -/
  productImage : Option { image : Prenex K (p+t) // graph = productGraph pair image } := none

def Construction.validity (C : Construction K p t) (target : Prenex K (p+t)) :=
  match C.productImage with
  | none => validityFormula (C.pair.source p) target C.graph
  | some image => productValidity C.pair image.val target

theorem Construction.validity_correct (model : RealModel K) (C : Construction K p t)
    (target : Prenex K (p+t)) (a : RealizationRegion.Point p) :
    (C.validity target).holds model a ↔
      ∃ h : C.pair.realization ≃ₜ fiber model target a, IsGraph h (relation model C.graph a) := by
  unfold Construction.validity
  split
  · rw [validityFormula_correct, Pair.fiber_source]
  · rename_i image _
    obtain ⟨image, eq⟩ := image
    dsimp only [Subtype.coe_mk]
    rw [eq, productValidity_correct]

/-- Close a formula over the coefficient space. This operation runs during
    synthesis, before the input coefficients have been specialized. -/
def universal (model : RealModel K) (f : Prenex K p) : Bool :=
  let named : RealizationRegion.Formula K (Fin 0) :=
    .all p (.atom f Sum.inr)
  Prenex.decideSentence model (named.compile id)

theorem universal_correct (model : RealModel K) (f : Prenex K p) :
    universal model f = true ↔ ∀ a, f.holds model a := by
  simp only [universal, Prenex.decideSentence_correct, Formula.compile_correct, Formula.all_holds,
    Formula.holds]
  rfl

/-- Decide whether a leaf can serve every input still possible on a branch. -/
def Construction.covers (model : RealModel K) (C : Construction K p t)
    (target : Prenex K (p+t)) (branch : Prenex K p) : Bool :=
  universal model (branch.neg.either (C.validity target))

theorem Construction.covers_correct (model : RealModel K) (C : Construction K p t)
    (target : Prenex K (p+t)) (branch : Prenex K p) :
    C.covers model target branch = true ↔ ∀ a, branch.holds model a →
      ∃ h : C.pair.realization ≃ₜ fiber model target a, IsGraph h (relation model C.graph a) := by
  rw [Construction.covers, universal_correct]
  apply forall_congr'
  intro a
  rw [Prenex.either_correct, Prenex.neg_correct, Construction.validity_correct]
  tauto

open OptimalStrategy
open CylindricalData (ExactPoint)

/-- Candidate observations and outputs, with charges in a common additive cost unit. -/
structure Catalog (K : Type) [Field K] [LinearOrder K] (p t : ℕ) where
  tests : List (Multi K p)
  leaves : List (Construction K p t)
  testCost : Multi K p → ℕ
  emitCost : Construction K p t → ℕ

/-- Generate observations sufficient to determine validity of every leaf on
    every sign class in coefficient space. -/
def derivedCatalog (target : Prenex K (p+t)) (leaves : List (Construction K p t))
    (testCost : Multi K p → ℕ) (emitCost : Construction K p t → ℕ) : Catalog K p t where
  leaves := leaves
  tests := SignDetermination.formulaTests (leaves.map (fun l => l.validity target))
  testCost := testCost
  emitCost := emitCost

def restrict (r : Prenex K p) (q : Multi K p) (s : Side) : Prenex K p :=
  r.both (.matrix (.atom q s))

def Catalog.problem (C : Catalog K p t) (model : RealModel K) (target : Prenex K (p+t)) :
    Problem (Multi K p) (Construction K p t) (Prenex K p) where
  tests := C.tests
  leaves := C.leaves
  empty r := universal model r.neg
  covers r l := l.covers model target r
  below r q := restrict r q .below
  on r q := restrict r q .on
  above r q := restrict r q .above
  testCost := C.testCost
  emitCost := C.emitCost

abbrev Strategy (K : Type) [Field K] [LinearOrder K] (p t : ℕ) :=
  Tree (Multi K p) (Construction K p t)

def observe {model : RealModel K} (a : ExactPoint model p) (q : Multi K p) : Side :=
  side (Multi.evalHom a.coefficients a.point q) 0

omit [IsStrictOrderedRing K] in
theorem observe_correct {model : RealModel K} (a : ExactPoint model p) (q : Multi K p) :
    observe a q = side (Multi.evalHom model.hom a.value q) 0 := by
  rw [← a.value_eval]
  exact AlgebraicRoot.map_side a.model.hom a.model.strictMono _

def ordering : Side → Ordering
  | .below => .lt
  | .on => .eq
  | .above => .gt

def specialize {model : RealModel K} (a : ExactPoint model p) (tree : Strategy K p t) :=
  tree.run (ordering ∘ observe a)

theorem specialize_correct {model : RealModel K} {a : ExactPoint model p} {D : Catalog K p t}
    {target : Prenex K (p+t)} {r : Prenex K p} {tree : Strategy K p t} {d : ℕ}
    (allowed : Admissible (D.problem model target) d r tree) (hr : r.holds model a.value) :
    ∃ l, specialize a tree = some l ∧
      ∃ h : l.pair.realization ≃ₜ fiber model target a.value, IsGraph h (relation model l.graph a.value) := by
  induction allowed with
  | dead empty =>
    exact ((Prenex.neg_correct model _ _).mp ((universal_correct model _).mp empty _ ) hr).elim
  | emit _ covers => exact ⟨_, rfl, (Construction.covers_correct ..).mp covers _ hr⟩
  | @ask d r q lo eq hi _ _ _ _ ihLo ihEq ihHi =>
    have hit : (restrict r q (observe a q)).holds model a.value :=
      (Prenex.both_correct model ..).mpr ⟨hr, (observe_correct a q).symm⟩
    cases e : observe a q <;> rw [e] at hit <;> simp only [specialize, Tree.run, Function.comp_apply, e, ordering]
    · exact ihLo hit
    · exact ihEq hit
    · exact ihHi hit

/-- The computed minimum carries soundness, a competitor lower bound, and a
    proof of infeasibility when the given catalog and depth do not suffice. -/
def Catalog.compile (D : Catalog K p t) (model : RealModel K) (target : Prenex K (p+t))
    (depth : ℕ) :=
  synthesize (D.problem model target) depth (.matrix (.truth true))

theorem Catalog.compile_correct (D : Catalog K p t) (model : RealModel K)
    (target : Prenex K (p+t)) (depth : ℕ) (tree : Strategy K p t)
    (found : (D.compile model target depth).result = some tree) (a : ExactPoint model p) :
    ∃ l, specialize a tree = some l ∧
      ∃ h : l.pair.realization ≃ₜ fiber model target a.value, IsGraph h (relation model l.graph a.value) :=
  specialize_correct ((D.compile model target depth).sound tree found) (by rfl)

def RealizesOn (model : RealModel K) (target : Prenex K (p+t)) (tree : Strategy K p t)
    (r : Prenex K p) : Prop :=
  ∀ a, r.holds model a → ∃ l, tree.run (fun q => ordering (side (Multi.evalHom model.hom a q) 0)) =
    some l ∧ (l.validity target).holds model a

theorem admissible_of_realizesOn {D : Catalog K p t} (model : RealModel K) (target : Prenex K (p+t))
    (tree : Strategy K p t) (r : Prenex K p) (d : ℕ) (depth : tree.height ≤ d)
    (used : tree.uses (· ∈ D.tests) (· ∈ D.leaves)) (good : RealizesOn model target tree r) :
    Admissible (D.problem model target) d r tree := by
  induction tree generalizing d r with
  | unreachable =>
    apply Admissible.dead
    apply (universal_correct model _).mpr
    intro a
    apply (Prenex.neg_correct model ..).mpr
    intro hr
    obtain ⟨_,eq,_⟩ := good a hr
    contradiction
  | emit l =>
    apply Admissible.emit used
    apply (l.covers_correct model target r).mpr
    intro a hr
    obtain ⟨k,eq,hk⟩ := good a hr
    cases eq
    exact (l.validity_correct model target a).mp hk
  | ask q lo eq hi ihLo ihEq ihHi =>
    obtain ⟨hq,ul,ue,uh⟩ := used
    simp only [OptimalStrategy.Tree.height] at depth
    cases d with
    | zero => omega
    | succ d =>
      apply Admissible.ask hq
      · apply ihLo _ d (by omega) ul
        intro a hr
        obtain ⟨hm,hs⟩ := (Prenex.both_correct model ..).mp hr
        change side (Multi.evalHom model.hom a q) 0 = .below at hs
        simpa only [Tree.run, hs, ordering] using good a hm
      · apply ihEq _ d (by omega) ue
        intro a hr
        obtain ⟨hm,hs⟩ := (Prenex.both_correct model ..).mp hr
        change side (Multi.evalHom model.hom a q) 0 = .on at hs
        simpa only [Tree.run, hs, ordering] using good a hm
      · apply ihHi _ d (by omega) uh
        intro a hr
        obtain ⟨hm,hs⟩ := (Prenex.both_correct model ..).mp hr
        change side (Multi.evalHom model.hom a q) 0 = .above at hs
        simpa only [Tree.run, hs, ordering] using good a hm

/-- At the number of distinct observations, bounded synthesis already competes
    with every finite correct tree over the catalog, regardless of its depth. -/
theorem Catalog.optimal_over_all_depths (D : Catalog K p t) (model : RealModel K)
    (target : Prenex K (p+t)) (other : Strategy K p t)
    (used : other.uses (· ∈ D.tests) (· ∈ D.leaves))
    (good : RealizesOn model target other (.matrix (.truth true))) :
    ∃ best, (D.compile model target D.tests.eraseDups.length).result = some best ∧
      (D.problem model target).cost best ≤ (D.problem model target).cost other := by
  let qs := D.tests.eraseDups
  let fixed := fun _ : Multi K p => Ordering.eq
  let small := other.compress qs fixed
  have feasible := admissible_of_realizesOn model target small (.matrix (.truth true)) qs.length
    (other.compress_height qs fixed) (other.compress_uses qs fixed used) (by
      intro a hr
      unfold small
      rw [Tree.compress_run _ _ _ _ used (fun q hq missing => (missing (List.mem_eraseDups.mpr hq)).elim)]
      exact good a hr)
  obtain ⟨best, eq, cheaper⟩ := (D.compile model target qs.length).optimal small feasible
  exact ⟨best, eq, cheaper.trans (other.compress_cost _ qs fixed)⟩

/-- Every real parameter tuple has an exact sample with the same observations
    and the same truth values for all candidate realization assertions. -/
theorem Catalog.exact_sample (D : Catalog K p t) (model : RealModel K) (target : Prenex K (p+t))
    (a : RealizationRegion.Point p) : ∃ b : ExactPoint model p,
      (∀ q ∈ D.tests, side (Multi.evalHom model.hom a q) 0 = observe b q) ∧
      ∀ l ∈ D.leaves, (l.validity target).holds model a ↔ (l.validity target).holds model b.value := by
  let fs := D.leaves.map fun l => l.validity target
  let ps := D.tests ++ SignDetermination.formulaTests fs
  let cad := ComputableCAD.cad model p ps
  obtain ⟨c, ⟨hc, ha⟩, _⟩ := cad.partition a
  have signs := cad.invariant c hc a ha
  refine ⟨c.sample, fun q hq => signs q (List.mem_append_left _ hq), fun l hl => ?_⟩
  apply SignDetermination.formulaTests_correct fs _ _ (List.mem_map_of_mem hl)
  intro q hq
  exact (signs q (List.mem_append_right _ hq)).trans (c.sign_correct q)

/-- Optimality against every correct finite competitor on exact specializations.
    The competitor pays only for the path actually executed on each input. -/
theorem Catalog.optimal_exact (D : Catalog K p t) (model : RealModel K)
    (target : Prenex K (p+t)) (other : Strategy K p t)
    (used : other.uses (· ∈ D.tests) (· ∈ D.leaves))
    (good : ∀ a : ExactPoint model p, ∃ l, specialize a other = some l ∧
      (l.validity target).holds model a.value)
    (budget : ℕ) (cost : ∀ a : ExactPoint model p,
      other.runCost D.testCost D.emitCost (ordering ∘ observe a) ≤ budget) :
    ∃ best, (D.compile model target D.tests.eraseDups.length).result = some best ∧
      (D.problem model target).cost best ≤ budget := by
  let obs (a : RealizationRegion.Point p) (q : Multi K p) := ordering (side (Multi.evalHom model.hom a q) 0)
  have transfer (a : RealizationRegion.Point p) :
      (∃ l, other.run (obs a) = some l ∧ (l.validity target).holds model a) ∧
      other.runCost D.testCost D.emitCost (obs a) ≤ budget := by
    obtain ⟨b,signs,valid⟩ := D.exact_sample model target a
    obtain ⟨eq,costEq⟩ := other.run_congr used D.testCost D.emitCost (obs a) (ordering ∘ observe b)
      (fun q hq => congrArg ordering (signs q hq))
    obtain ⟨l,hit,hl⟩ := good b
    exact ⟨⟨l,eq.trans hit,(valid l (other.run_mem used _ hit)).mpr hl⟩, costEq.trans_le (cost b)⟩
  obtain ⟨small,uses,bound,run⟩ := other.exists_pruned (D.problem model target) obs Set.univ budget
    used (fun a _ => (transfer a).2)
  obtain ⟨best,hit,cheap⟩ := D.optimal_over_all_depths model target small uses (by
    intro a _
    change ∃ l, small.run (obs a) = some l ∧ _
    rw [run a (Set.mem_univ a)]
    exact (transfer a).1)
  exact ⟨best,hit,cheap.trans bound⟩

/-- The synthesized tree's reported worst-case cost is incurred by an exact input. -/
theorem Catalog.attains_cost (D : Catalog K p t) (model : RealModel K)
    (target : Prenex K (p+t)) (best : Strategy K p t)
    (found : (D.compile model target D.tests.eraseDups.length).result = some best) :
    ∃ a : ExactPoint model p, best.runCost D.testCost D.emitCost (ordering ∘ observe a) =
      (D.problem model target).cost best := by
  let P := D.problem model target
  have upper (a : ExactPoint model p) := best.runCost_le P (ordering ∘ observe a)
  obtain ⟨a₀,_,_⟩ := D.exact_sample model target (fun _ => 0)
  by_cases h0 : P.cost best = 0
  · exact ⟨a₀, le_antisymm (upper a₀) (h0 ▸ Nat.zero_le _)⟩
  by_contra! miss
  have bounded (a : ExactPoint model p) :
      best.runCost D.testCost D.emitCost (ordering ∘ observe a) ≤ P.cost best - 1 := by
    have h := upper a
    have ne := miss a
    change best.runCost D.testCost D.emitCost (ordering ∘ observe a) ≤ P.cost best at h
    change best.runCost D.testCost D.emitCost (ordering ∘ observe a) ≠ P.cost best at ne
    omega
  have allowed := (D.compile model target _).sound best found
  obtain ⟨tree,hit,bound⟩ := D.optimal_exact model target best allowed.uses (fun a => by
    obtain ⟨l,hl,ok⟩ := D.compile_correct model target _ best found a
    exact ⟨l,hl,(l.validity_correct model target a.value).mpr ok⟩) _ bounded
  rw [found] at hit
  cases hit
  change P.cost best ≤ P.cost best - 1 at bound
  omega

/-- An observation class admits a leaf when one construction works at
    every parameter tuple in the class. Different classes may share a leaf. -/
abbrev SameSigns (model : RealModel K) (qs : List (Multi K p)) (a b : RealizationRegion.Point p) :=
  SignDetermination.SameSigns model qs a b

def Catalog.CoversClasses (D : Catalog K p t) (model : RealModel K) (target : Prenex K (p+t)) :=
  ∀ a, ∃ l ∈ D.leaves, ∀ b, SameSigns model D.tests a b → (l.validity target).holds model b

private theorem class_leaf_of_admissible {D : Catalog K p t} {model : RealModel K}
    {target : Prenex K (p+t)} {r : Prenex K p} {tree : Strategy K p t} {d : ℕ}
    (allowed : Admissible (D.problem model target) d r tree) (a : RealizationRegion.Point p)
    (hr : r.holds model a) :
    ∃ l ∈ D.leaves, ∀ b, r.holds model b → SameSigns model D.tests a b →
      (l.validity target).holds model b := by
  induction allowed with
  | dead empty =>
    exact ((Prenex.neg_correct model ..).mp ((universal_correct model _).mp empty a) hr).elim
  | emit mem covers =>
    exact ⟨_, mem, fun b hb _ => (Construction.validity_correct ..).mpr
      ((Construction.covers_correct ..).mp covers b hb)⟩
  | @ask d r q lo eq hi hq _ _ _ ihLo ihEq ihHi =>
    let s := side (Multi.evalHom model.hom a q) 0
    have hit : (restrict r q s).holds model a := (Prenex.both_correct model ..).mpr ⟨hr,rfl⟩
    have carry (b) (hb : r.holds model b) (agree : SameSigns model D.tests a b) :
        (restrict r q s).holds model b := (Prenex.both_correct model ..).mpr ⟨hb, (agree q hq).symm⟩
    cases e : s <;> rw [e] at hit carry
    · obtain ⟨l,hl,h⟩ := ihLo hit
      exact ⟨l,hl, fun b hb agree => h b (carry b hb agree) agree⟩
    · obtain ⟨l,hl,h⟩ := ihEq hit
      exact ⟨l,hl, fun b hb agree => h b (carry b hb agree) agree⟩
    · obtain ⟨l,hl,h⟩ := ihHi hit
      exact ⟨l,hl, fun b hb agree => h b (carry b hb agree) agree⟩

private theorem admissible_of_classes {D : Catalog K p t} {model : RealModel K} {target : Prenex K (p+t)}
    (cover : D.CoversClasses model target) (qs : List (Multi K p)) (r : Prenex K p)
    (listed : ∀ q ∈ qs, q ∈ D.tests)
    (past : ∀ a b, r.holds model a → r.holds model b → SameSigns model qs a b →
      SameSigns model D.tests a b) :
    ∃ tree, Admissible (D.problem model target) qs.length r tree := by
  induction qs generalizing r with
  | nil =>
    by_cases inhabited : ∃ a, r.holds model a
    · obtain ⟨a, ha⟩ := inhabited
      obtain ⟨l, hl, good⟩ := cover a
      refine ⟨.emit l, .emit hl ((l.covers_correct model target r).mpr ?_)⟩
      intro b hb
      apply (l.validity_correct model target b).mp
      exact good b (past a b ha hb (by simp [SameSigns, SignDetermination.SameSigns]))
    · refine ⟨.unreachable, .dead ((universal_correct model _).mpr ?_)⟩
      intro a
      exact (Prenex.neg_correct model ..).mpr (fun ha => inhabited ⟨a,ha⟩)
  | cons q qs ih =>
    have child (s : Side) : ∃ tree, Admissible (D.problem model target) qs.length (restrict r q s) tree := by
      apply ih _ (fun x hx => listed x (List.mem_cons_of_mem _ hx))
      intro a b ha hb agree
      obtain ⟨hra,hsa⟩ := (Prenex.both_correct model ..).mp ha
      obtain ⟨hrb,hsb⟩ := (Prenex.both_correct model ..).mp hb
      apply past a b hra hrb
      intro k hk
      rcases List.mem_cons.mp hk with rfl | mem
      · exact hsa.trans hsb.symm
      · exact agree k mem
    obtain ⟨lo,hl⟩ := child .below
    obtain ⟨eq,he⟩ := child .on
    obtain ⟨hi,hh⟩ := child .above
    exact ⟨.ask q lo eq hi, .ask (listed q (by simp)) hl he hh⟩

/-- Exact existence criterion for synthesis. Failure at the complete horizon
    means that one realized sign class has no common output construction. -/
theorem Catalog.compile_isSome_iff (D : Catalog K p t) (model : RealModel K)
    (target : Prenex K (p+t)) :
    (D.compile model target D.tests.eraseDups.length).result.isSome = true ↔
      D.CoversClasses model target := by
  let plan := D.compile model target D.tests.eraseDups.length
  constructor
  · intro yes a
    obtain ⟨tree, eq⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨l,hl,h⟩ := class_leaf_of_admissible (plan.sound tree eq) a (by rfl)
    exact ⟨l,hl, fun b agree => h b (by rfl) agree⟩
  · intro cover
    obtain ⟨tree,ht⟩ := admissible_of_classes cover D.tests.eraseDups (.matrix (.truth true))
      (fun _ => List.mem_eraseDups.mp) (fun _ _ _ _ h q mem => h q (List.mem_eraseDups.mpr mem))
    obtain ⟨best,eq,_⟩ := plan.optimal tree ht
    exact Option.isSome_iff_exists.mpr ⟨best,eq⟩

/-- In the generated catalog ordinary pointwise coverage suffices. The
    observations impose no additional obstruction to strategy existence. -/
theorem derivedCatalog_complete (model : RealModel K) (target : Prenex K (p+t))
    (leaves : List (Construction K p t)) (testCost : Multi K p → ℕ)
    (emitCost : Construction K p t → ℕ) :
    let D := derivedCatalog target leaves testCost emitCost
    (D.compile model target D.tests.eraseDups.length).result.isSome = true ↔
      ∀ a, ∃ l ∈ leaves, ∃ h : l.pair.realization ≃ₜ fiber model target a,
        IsGraph h (relation model l.graph a) := by
  dsimp only
  rw [Catalog.compile_isSome_iff]
  constructor
  · intro covers a
    obtain ⟨l,hl,good⟩ := covers a
    exact ⟨l,hl,(l.validity_correct model target a).mp (good a (fun _ _ => rfl))⟩
  · intro covered a
    obtain ⟨l,hl,h⟩ := covered a
    refine ⟨l,hl,fun b agree => ?_⟩
    let fs : List (Prenex K p) := leaves.map fun c => c.validity target
    change SameSigns model (SignDetermination.formulaTests fs) a b at agree
    have uniform := SignDetermination.formulaTests_correct fs
      (a := a) (b := b) (model := model) agree (l.validity target) (List.mem_map_of_mem hl)
    exact uniform.mp ((l.validity_correct model target a).mpr h)

end CertifiedTopology.SimplicialConstruction
