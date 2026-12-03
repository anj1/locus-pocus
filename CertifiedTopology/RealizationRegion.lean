module

public import CertifiedTopology.CADClosure

@[expose] public section

namespace CertifiedTopology.RealizationRegion

open CADDecision ExecutableIsolation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- First-order formulas with named coordinate blocks, compiled into the CAD language.
    A binder adds its block to the right summand of the variable names. -/
inductive Formula (K : Type) [Field K] [LinearOrder K] : Type → Type 1 where
  | atom {V : Type} {n : ℕ} (f : Prenex K n) (args : Fin n → V) : Formula K V
  | neg {V : Type} (f : Formula K V) : Formula K V
  | conj {V : Type} (f g : Formula K V) : Formula K V
  | ex {V : Type} (k : ℕ) (f : Formula K (V ⊕ Fin k)) : Formula K V

namespace Formula

variable {V : Type}

def compile : {V : Type} → Formula K V → {n : ℕ} → (V → Fin n) → Prenex K n
  | _, .atom f args, _, env => f.rename (env ∘ args)
  | _, .neg f, _, env => (compile f env).neg
  | _, .conj f g, _, env => (compile f env).both (compile g env)
  | _, .ex k f, n, env =>
    existsVector n k (compile f (Sum.elim (Fin.castAdd k ∘ env) (Fin.natAdd n)))

def holds (model : RealModel K) : {V : Type} → Formula K V → (V → ℝ) → Prop
  | _, .atom f args, x => f.holds model (x ∘ args)
  | _, .neg f, x => ¬holds model f x
  | _, .conj f g, x => holds model f x ∧ holds model g x
  | _, .ex k f, x => ∃ y : Fin k → ℝ, holds model f (Sum.elim x y)

theorem compile_correct (model : RealModel K) (f : Formula K V)
    {n : ℕ} (env : V → Fin n) (x : Fin n → ℝ) :
    (f.compile env).holds model x ↔ f.holds model (x ∘ env) := by
  induction f generalizing n with
  | atom f args => exact Prenex.rename_correct model _ _ _
  | neg f ih => exact (Prenex.neg_correct model _ _).trans (not_congr (ih _ _))
  | conj f g ih jh =>
    exact (Prenex.both_correct model _ _ _).trans (and_congr (ih _ _) (jh _ _))
  | ex k f ih =>
    rw [compile, existsVector_correct]
    apply exists_congr
    intro y
    refine (ih _ _).trans ?_
    have eq : Fin.append x y ∘ Sum.elim (Fin.castAdd k ∘ env) (Fin.natAdd n) =
        Sum.elim (x ∘ env) y := by
      funext i
      cases i <;> simp [Function.comp_def]
    rw [eq]

def imp (f g : Formula K V) := (f.conj g.neg).neg

def all (k : ℕ) (f : Formula K (V ⊕ Fin k)) := (ex k f.neg).neg

omit [IsStrictOrderedRing K] in
@[simp] theorem imp_holds (model : RealModel K) (f g : Formula K V) (x : V → ℝ) :
    (f.imp g).holds model x ↔ (f.holds model x → g.holds model x) := by
  simp [imp, holds]

omit [IsStrictOrderedRing K] in
@[simp] theorem all_holds (model : RealModel K) (k : ℕ) (f : Formula K (V ⊕ Fin k))
    (x : V → ℝ) : (all k f).holds model x ↔ ∀ y, f.holds model (Sum.elim x y) := by
  simp [all, holds]

end Formula

def iffForm {V : Type} (f g : Formula K V) := (f.imp g).conj (g.imp f)

def positive {V : Type} (e : V) : Formula K V :=
  .atom (.matrix (.atom (Multi.coordinate (0 : Fin 1)) .above)) (fun _ => e)

def boxForm {V : Type} {n : ℕ} (x y : Fin n → V) (r : V) : Formula K V :=
  .atom (.matrix (proximity n)) (Fin.append (Fin.snoc x r) y)

omit [IsStrictOrderedRing K] in
private theorem positive_correct {V : Type} (model : RealModel K) (v : V → ℝ) (e : V) :
    (positive (K := K) e).holds model v ↔ 0 < v e := by
  simp [positive, Formula.holds, Prenex.holds, SignFormula.holds, side_above]

private theorem box_correct {V : Type} {n : ℕ} (model : RealModel K) (v : V → ℝ)
    (x y : Fin n → V) (r : V) (hr : 0 < v r) :
    (boxForm (K := K) x y r).holds model v ↔ dist (v ∘ x) (v ∘ y) < v r := by
  change (proximity n).holds model _ ↔ _
  convert proximity_correct model (v ∘ x) (v ∘ y) hr using 2
  funext i
  cases i using Fin.addCases with
  | left i => cases i using Fin.lastCases <;> simp [Function.comp_def]
  | right i => simp [Function.comp_def]

def closeForm {V : Type} {n : ℕ} (x y : Fin n → V) (r : V) : Formula K V :=
  (positive r).conj (boxForm x y r)

private theorem close_correct {V : Type} {n : ℕ} (model : RealModel K) (v : V → ℝ)
    (x y : Fin n → V) (r : V) :
    (closeForm (K := K) x y r).holds model v ↔ dist (v ∘ x) (v ∘ y) < v r := by
  change (_ ∧ _) ↔ _
  rw [positive_correct]
  constructor
  · rintro ⟨hr, hb⟩
    exact (box_correct model v x y r hr).mp hb
  · intro h
    have hr := lt_of_le_of_lt dist_nonneg h
    exact ⟨hr, (box_correct model v x y r hr).mpr h⟩

variable {p s t : ℕ}

/-- The graph uses parameter, source and target blocks. -/
def edge {V : Type} (g : Prenex K (p+(s+t))) (a : Fin p → V)
    (x : Fin s → V) (y : Fin t → V) : Formula K V :=
  .atom g (Fin.append a (Fin.append x y))

def old {V : Type} {n k : ℕ} (v : Fin n → V) : Fin n → V ⊕ Fin k := Sum.inl ∘ v

def newVars {V : Type} {k : ℕ} : Fin k → V ⊕ Fin k := Sum.inr

def domainFormula (dom : Prenex K (p+s)) (g : Prenex K (p+(s+t))) :
    Formula K (Fin p) :=
  Formula.all s <| iffForm (.atom dom (Fin.append Sum.inl newVars))
    (.ex t (edge g (old Sum.inl) (old newVars) newVars))

def continuityFormula (g : Prenex K (p+(s+t))) : Formula K (Fin p) :=
  Formula.all s <| Formula.all t <|
    let a := old Sum.inl
    let x := old newVars
    let y := newVars
    (edge g a x y).imp <| Formula.all 1 <| (positive (newVars 0)).imp <|
      .ex 1 <| (positive (newVars 0)).conj <| Formula.all s <| Formula.all t <|
        (edge g (old (old (old (old a)))) (old newVars) newVars).imp <|
        (closeForm (old (old (old (old x)))) (old newVars) (Sum.inl (Sum.inl (newVars 0)))).imp
          (closeForm (old (old (old (old y)))) newVars (Sum.inl (Sum.inl (Sum.inl (newVars 0)))))

abbrev Point (n : ℕ) := Fin n → ℝ

def fiber (model : RealModel K) (dom : Prenex K (p+s)) (a : Point p) : Set (Point s) :=
  {x | dom.holds model (Fin.append a x)}

def relation (model : RealModel K) (g : Prenex K (p+(s+t))) (a : Point p)
    (x : Point s) (y : Point t) := g.holds model (Fin.append a (Fin.append x y))

def hasPoint (f : Prenex K (p+s)) : Prenex K p := existsVector p s f

theorem hasPoint_correct (model : RealModel K) (f : Prenex K (p+s)) (a : Point p) :
    (hasPoint f).holds model a ↔ (fiber model f a).Nonempty :=
  existsVector_correct model a s f

/-- A coordinate cut between two points is witnessed by a point on each side.
    The point blocks have disjoint scopes, so only one extra scalar is live. -/
def crossesCut (f : Prenex K (p+s)) (i : Fin s) : Prenex K p :=
  let sideOf (sign : Side) : Prenex K (p+1) :=
    let point := Fin.natAdd (p+1)
    let params := Fin.castAdd s ∘ Fin.castSucc
    let cut := Fin.castAdd s (Fin.last p)
    existsVector (p+1) s <| (f.rename (Fin.append params point)).both
      (.matrix (.atom (Multi.coordinate (point i) - Multi.coordinate cut) sign))
  .exists_ ((sideOf .below).both (sideOf .above))

theorem crossesCut_correct (model : RealModel K) (f : Prenex K (p+s)) (i : Fin s) (a : Point p) :
    (crossesCut f i).holds model a ↔ ∃ x ∈ fiber model f a, ∃ y ∈ fiber model f a, x i < y i := by
  have sideOf (r : ℝ) (sign : Side) (z : Point s) :
      ((f.rename (Fin.append (Fin.castAdd s ∘ Fin.castSucc) (Fin.natAdd (p+1)))).both
        (.matrix (.atom (Multi.coordinate (Fin.natAdd (p+1) i) -
          Multi.coordinate (Fin.castAdd s (Fin.last p))) sign))).holds model
          (Fin.append (Fin.snoc a r) z) ↔ z ∈ fiber model f a ∧ side (z i - r) 0 = sign := by
    rw [Prenex.both_correct, Prenex.rename_correct]
    have reindex : Fin.append (Fin.snoc a r) z ∘
        Fin.append (Fin.castAdd s ∘ Fin.castSucc) (Fin.natAdd (p+1)) = Fin.append a z := by
      funext j
      cases j using Fin.addCases <;> simp [Function.comp_def]
    simp [reindex, fiber, Prenex.holds, SignFormula.holds]
  simp only [crossesCut, Prenex.holds, Prenex.both_correct, existsVector_correct, sideOf,
    side_below, side_above, sub_neg, sub_pos]
  constructor
  · rintro ⟨r, ⟨x,hx,l⟩, y,hy,u⟩
    exact ⟨x,hx,y,hy,l.trans u⟩
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨r,l,u⟩ := exists_between h
    exact ⟨r, ⟨x,hx,l⟩, y,hy,u⟩

def noCuts (f : Prenex K (p+s)) : List (Fin s) → Prenex K p
  | [] => .matrix (.truth true)
  | i :: is => (crossesCut f i).neg.both (noCuts f is)

theorem noCuts_correct (model : RealModel K) (f : Prenex K (p+s)) (a : Point p) (is : List (Fin s)) :
    (noCuts f is).holds model a ↔ ∀ i ∈ is, ¬∃ x ∈ fiber model f a, ∃ y ∈ fiber model f a, x i < y i := by
  induction is with
  | nil => simp [noCuts, Prenex.holds, SignFormula.holds]
  | cons i is ih => simp [noCuts, Prenex.both_correct, Prenex.neg_correct, crossesCut_correct, ih]

def atMostOne (f : Prenex K (p+s)) := noCuts f (List.finRange s)

theorem atMostOne_correct (model : RealModel K) (f : Prenex K (p+s)) (a : Point p) :
    (atMostOne f).holds model a ↔ (fiber model f a).Subsingleton := by
  simp only [atMostOne, noCuts_correct, List.mem_finRange, true_implies]
  constructor
  · intro h x hx y hy
    funext i
    exact le_antisymm (le_of_not_gt fun lt => h i ⟨y,hy,x,hx,lt⟩)
      (le_of_not_gt fun lt => h i ⟨x,hx,y,hy,lt⟩)
  · rintro h i ⟨x,hx,y,hy,lt⟩
    rw [h hx hy] at lt
    exact lt_irrefl _ lt

def equalFibers (f g : Prenex K (p+s)) : Prenex K p :=
  (hasPoint ((f.both g.neg).either (g.both f.neg))).neg

theorem equalFibers_correct (model : RealModel K) (f g : Prenex K (p+s)) (a : Point p) :
    (equalFibers f g).holds model a ↔ fiber model f a = fiber model g a := by
  simp only [equalFibers, Prenex.neg_correct, hasPoint, existsVector_correct, Prenex.either_correct,
    Prenex.both_correct, Prenex.neg_correct, Set.ext_iff, fiber, Set.mem_ofPred_eq]
  grind

def ContinuousRelation {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (G : X → Y → Prop) :=
  ∀ x y, G x y → ∀ e > (0 : ℝ), ∃ d > (0 : ℝ), ∀ x' y', G x' y' →
    dist x x' < d → dist y y' < e

private theorem comp_append {V W : Type} {n m : ℕ} (v : V → W)
    (a : Fin n → V) (b : Fin m → V) :
    v ∘ Fin.append a b = Fin.append (v ∘ a) (v ∘ b) := by
  funext i
  cases i using Fin.addCases <;> simp [Function.comp_def]

omit [IsStrictOrderedRing K] in
private theorem domain_correct (model : RealModel K) (dom : Prenex K (p+s))
    (g : Prenex K (p+(s+t))) (a : Point p) :
    (domainFormula dom g).holds model a ↔
      ∀ x, x ∈ fiber model dom a ↔ ∃ y, relation model g a x y := by
  simp only [domainFormula, iffForm, Formula.all_holds, Formula.holds, Formula.imp_holds,
    edge, comp_append, old, newVars, fiber, relation, Set.mem_ofPred_eq, iff_def]
  exact ⟨id, id⟩

private theorem continuity_correct (model : RealModel K) (g : Prenex K (p+(s+t)))
    (a : Point p) :
    (continuityFormula g).holds model a ↔ ContinuousRelation (relation model g a) := by
  simp only [continuityFormula, Formula.all_holds, Formula.imp_holds, Formula.holds,
    positive_correct, close_correct, edge, comp_append, old, newVars, ContinuousRelation, relation]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro _
  constructor
  · intro h e he
    obtain ⟨d, hd, nearby⟩ := h (fun _ => e) he
    refine ⟨d 0, hd, ?_⟩
    intro u v huv hu
    specialize nearby u v huv
    exact nearby hu
  · intro h e he
    obtain ⟨d, hd, nearby⟩ := h (e 0) he
    refine ⟨fun _ => d, hd, ?_⟩
    intro u v huv hu
    exact nearby u v huv hu


def transpose (g : Prenex K (p+(s+t))) : Prenex K (p+(t+s)) :=
  g.rename <| Fin.append (Fin.castAdd (t+s))
    (Fin.append (Fin.natAdd p ∘ Fin.natAdd t) (Fin.natAdd p ∘ Fin.castAdd s))

private theorem transpose_correct (model : RealModel K) (g : Prenex K (p+(s+t)))
    (a : Point p) (x : Point s) (y : Point t) :
    relation model (transpose g) a y x ↔ relation model g a x y := by
  unfold relation transpose
  rw [Prenex.rename_correct]
  simp only [comp_append]
  simp [Function.comp_def]

/-- The coefficient locus where the given graph realizes the given source and
    target fibers. Both the forward and inverse continuity clauses are relative
    to the graph; neither fiber needs to be closed or bounded. -/
def validityFormula (source : Prenex K (p+s)) (target : Prenex K (p+t))
    (g : Prenex K (p+(s+t))) : Prenex K p :=
  let rev := transpose g
  ((domainFormula source g).conj ((domainFormula target rev).conj
    ((continuityFormula g).conj (continuityFormula rev)))).compile id

section Graph

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable {A : Set X} {B : Set Y} {G : X → Y → Prop}

/-- Equality with the entire graph, including exclusion of extraneous points. -/
def IsGraph (h : A ≃ₜ B) (G : X → Y → Prop) :=
  ∀ x y, G x y ↔ ∃ u : A, u.val = x ∧ (h u).val = y

private theorem rightUnique (cont : ContinuousRelation G) {x y z} (hy : G x y)
    (hz : G x z) : y = z := by
  apply eq_of_forall_dist_le
  intro e he
  obtain ⟨d, hd, bound⟩ := cont x y hy e he
  exact (bound x z hz (by simpa using hd)).le

private theorem continuous_selection {f : A → B} (sections : ∀ u : A, G u (f u))
    (cont : ContinuousRelation G) : Continuous f := by
  apply Metric.continuous_iff.mpr
  intro b e he
  obtain ⟨d, hd, bound⟩ := cont b (f b) (sections b) e he
  refine ⟨d, hd, fun a ha => ?_⟩
  change dist (f a).val (f b).val < e
  rw [dist_comm]
  apply bound a (f a) (sections a)
  rwa [dist_comm]

private theorem homeomorph_of_conditions
    (dom : ∀ x, x ∈ A ↔ ∃ y, G x y) (ran : ∀ y, y ∈ B ↔ ∃ x, G x y)
    (forward : ContinuousRelation G) (backward : ContinuousRelation (fun y x => G x y)) :
    ∃ h : A ≃ₜ B, IsGraph h G := by
  classical
  choose f hf using fun x : A => (dom x).mp x.property
  choose r hr using fun y : B => (ran y).mp y.property
  let F (x : A) : B := ⟨f x, (ran _).mpr ⟨x, hf x⟩⟩
  let R (y : B) : A := ⟨r y, (dom _).mpr ⟨y, hr y⟩⟩
  let h : A ≃ₜ B := {
    toFun := F
    invFun := R
    left_inv := fun x => Subtype.ext (rightUnique backward (hr (F x)) (hf x))
    right_inv := fun y => Subtype.ext (rightUnique forward (hf (R y)) (hr y))
    continuous_toFun := continuous_selection hf forward
    continuous_invFun := continuous_selection hr backward }
  refine ⟨h, fun x y => ?_⟩
  constructor
  · intro hxy
    let u : A := ⟨x, (dom _).mpr ⟨y, hxy⟩⟩
    exact ⟨u, rfl, rightUnique forward (hf u) hxy⟩
  · rintro ⟨u, rfl, rfl⟩
    exact hf u

private theorem continuous_graph {f : A → B} (hf : Continuous f)
    (graph : ∀ x y, G x y ↔ ∃ u : A, u.val = x ∧ (f u).val = y) :
    ContinuousRelation G := by
  intro x y xy e he
  obtain ⟨u, rfl, rfl⟩ := (graph _ _).mp xy
  obtain ⟨d, hd, bound⟩ := Metric.continuous_iff.mp hf u e he
  refine ⟨d, hd, ?_⟩
  intro x y xy hu
  obtain ⟨v, rfl, rfl⟩ := (graph _ _).mp xy
  rw [dist_comm] at hu ⊢
  exact bound v hu

private theorem inverse_graph (h : A ≃ₜ B) (hg : IsGraph h G) :
    IsGraph h.symm (fun y x => G x y) := by
  intro y x
  change G x y ↔ _
  rw [hg]
  constructor
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨h u, rfl, by simp⟩
  · rintro ⟨v, rfl, rfl⟩
    exact ⟨h.symm v, rfl, by simp⟩

/-- A Cartesian product relation is the full graph of a homeomorphism
    exactly when both carriers are empty, or both are singletons and the
    second factor equals the requested range. -/
theorem product_graph_iff (D : Set Y) :
    (∃ h : A ≃ₜ B, IsGraph h (fun x y => x ∈ A ∧ y ∈ D)) ↔
      (¬A.Nonempty ∧ ¬B.Nonempty) ∨
      (A.Nonempty ∧ A.Subsingleton ∧ B.Nonempty ∧ B.Subsingleton ∧ D = B) := by
  classical
  constructor
  · rintro ⟨h, hg⟩
    by_cases ha : A.Nonempty
    · obtain ⟨x,hx⟩ := ha
      let u : A := ⟨x,hx⟩
      have image (v : A) : (h v).val ∈ D := ((hg _ _).mpr ⟨v,rfl,rfl⟩).2
      have unique (v : A) {y} (hy : y ∈ D) : (h v).val = y := by
        obtain ⟨w, hw, eq⟩ := (hg _ _).mp ⟨v.property,hy⟩
        exact (Subtype.ext hw : w = v) ▸ eq
      have same : D = B := by
        ext y
        constructor
        · intro hy
          exact (unique u hy) ▸ (h u).property
        · intro hy
          obtain ⟨v, hv⟩ := h.surjective ⟨y,hy⟩
          simpa only [hv] using image v
      refine Or.inr ⟨⟨x,hx⟩, ?_, ⟨_, (h u).property⟩, ?_, same⟩
      · intro x hx z hz
        exact congrArg Subtype.val (h.injective (Subtype.ext (unique ⟨x,hx⟩ (image ⟨z,hz⟩))))
      · intro y hy z hz
        exact (unique u (same.symm ▸ hy)).symm.trans (unique u (same.symm ▸ hz))
    · exact Or.inl ⟨ha, fun ⟨y,hy⟩ => ha ⟨_, (h.symm ⟨y,hy⟩).property⟩⟩
  · rintro (⟨ha,hb⟩ | ⟨ha,ua,hb,ub,rfl⟩)
    · have : IsEmpty A := ⟨fun x => ha ⟨_,x.property⟩⟩
      have : IsEmpty B := ⟨fun y => hb ⟨_,y.property⟩⟩
      exact ⟨Homeomorph.empty, fun x y => ⟨fun h => (ha ⟨x,h.1⟩).elim,
        fun ⟨u,_⟩ => isEmptyElim u⟩⟩
    · have : Subsingleton A := ⟨fun u v => Subtype.ext (ua u.property v.property)⟩
      have : Subsingleton D := ⟨fun u v => Subtype.ext (ub u.property v.property)⟩
      let h : A ≃ₜ D := {
        toFun := fun _ => ⟨_,hb.choose_spec⟩
        invFun := fun _ => ⟨_,ha.choose_spec⟩
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
      exact ⟨h, fun x y => ⟨fun ⟨hx,hy⟩ => ⟨⟨x,hx⟩, rfl, ub (h ⟨x,hx⟩).property hy⟩,
        fun ⟨v,hx,hy⟩ => ⟨hx ▸ v.property, hy ▸ (h v).property⟩⟩⟩

end Graph

theorem validityFormula_correct (model : RealModel K) (source : Prenex K (p+s))
    (target : Prenex K (p+t)) (g : Prenex K (p+(s+t))) (a : Point p) :
    (validityFormula source target g).holds model a ↔
      ∃ h : fiber model source a ≃ₜ fiber model target a, IsGraph h (relation model g a) := by
  simp only [validityFormula, Formula.compile_correct, Formula.holds, Function.comp_id,
    domain_correct, continuity_correct]
  have rev : relation model (transpose g) a = fun y x => relation model g a x y :=
    funext fun y => funext fun x => propext (transpose_correct model g a x y)
  rw [rev]
  constructor
  · rintro ⟨dom, ran, forward, backward⟩
    exact homeomorph_of_conditions dom ran forward backward
  · rintro ⟨h, hg⟩
    have hi := inverse_graph h hg
    refine ⟨?_, ?_, continuous_graph h.continuous hg, continuous_graph h.symm.continuous hi⟩
    · intro x
      constructor
      · intro hx
        exact ⟨_, (hg _ _).mpr ⟨⟨x,hx⟩, rfl, rfl⟩⟩
      · rintro ⟨y, hy⟩
        obtain ⟨u, rfl, _⟩ := (hg _ _).mp hy
        exact u.property
    · intro y
      constructor
      · intro hy
        exact ⟨_, (hi _ _).mpr ⟨⟨y,hy⟩, rfl, rfl⟩⟩
      · rintro ⟨x, hx⟩
        obtain ⟨v, rfl, _⟩ := (hi _ _).mp hx
        exact v.property

end CertifiedTopology.RealizationRegion
