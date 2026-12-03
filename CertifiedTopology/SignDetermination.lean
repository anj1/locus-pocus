module

public import CertifiedTopology.CADDecision
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

namespace CertifiedTopology.SignDetermination

open Set Polynomial ComputableCAD CylindricalData ExecutableIsolation CADStacks

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {model : RealModel K}

def SameSigns (model : RealModel K) (qs : List (Multi K n)) (a b : Fin n → ℝ) :=
  ∀ q ∈ qs, side (Multi.evalHom model.hom a q) 0 = side (Multi.evalHom model.hom b q) 0

/-- The original polynomial and its successive derivatives in the last coordinate. -/
def derivatives (p : Poly K n) : ℕ → List (Poly K n)
  | 0 => [p]
  | k+1 => p :: derivatives p.derivative k

omit [IsStrictOrderedRing K] in
private theorem self_mem (p : Poly K n) (k : ℕ) : p ∈ derivatives p k := by
  cases k <;> simp [derivatives]

private theorem side_between {a b z : ℝ} (same : side a 0 = side b 0)
    (between : a ≤ z ∧ z ≤ b ∨ b ≤ z ∧ z ≤ a) : side z 0 = side a 0 := by
  unfold side at *
  split_ifs at * <;> grind

private theorem monotone_or_antitone {f : ℝ[X]} {a b : ℝ} (h : ∀ z ∈ Icc a b,
    side (f.derivative.eval z) 0 = side (f.derivative.eval a) 0) :
    MonotoneOn (fun z => f.eval z) (Icc a b) ∨ AntitoneOn (fun z => f.eval z) (Icc a b) := by
  by_cases neg : f.derivative.eval a < 0
  · right
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) f.continuous.continuousOn f.differentiable.differentiableOn
    intro z hz
    rw [f.deriv]
    exact ((side_congr (h z (interior_subset hz))).1.mpr neg).le
  · left
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) f.continuous.continuousOn f.differentiable.differentiableOn
    intro z hz
    rw [f.deriv]
    exact le_of_not_gt (fun hn => neg ((side_congr (h z (interior_subset hz))).1.mp hn))

omit [IsStrictOrderedRing K] in
/-- On a fiber, equal signs of all derivatives at the endpoints imply the
    same signs throughout the interval, even when specialization drops degree. -/
theorem derivative_signs_between (x : Fin n → ℝ) {a b : ℝ} (ab : a ≤ b) (k : ℕ)
    (p : Poly K n) (degree : (specialized model p x).natDegree ≤ k)
    (agree : ∀ q ∈ derivatives p k, side ((specialized model q x).eval a) 0 =
      side ((specialized model q x).eval b) 0) :
    ∀ q ∈ derivatives p k, ∀ z ∈ Icc a b, side ((specialized model q x).eval z) 0 =
      side ((specialized model q x).eval a) 0 := by
  induction k generalizing p with
  | zero =>
    intro q hq z _
    obtain rfl : q = p := List.mem_singleton.mp hq
    rw [eq_C_of_natDegree_le_zero degree]
    simp
  | succ k ih =>
    have deriv : specialized model p.derivative x = (specialized model p x).derivative := by
      simp [specialized, derivative_map]
    have degree' : (specialized model p.derivative x).natDegree ≤ k := by
      rw [deriv]
      have := natDegree_derivative_le (specialized model p x)
      omega
    have inside := ih p.derivative degree' (fun q hq => agree q (List.mem_cons_of_mem _ hq))
    intro q hq z hz
    rcases List.mem_cons.mp hq with eq | hq
    · subst q
      have hd := inside p.derivative (self_mem ..)
      rw [deriv] at hd
      have same := agree p (List.mem_cons_self ..)
      apply side_between same
      rcases monotone_or_antitone hd with inc | dec
      · exact Or.inl ⟨inc (left_mem_Icc.mpr ab) hz hz.1, inc hz (right_mem_Icc.mpr ab) hz.2⟩
      · exact Or.inr ⟨dec hz (right_mem_Icc.mpr ab) hz.2, dec (left_mem_Icc.mpr ab) hz hz.1⟩
    · exact inside q hq z hz

def liftTests (ps : List (Poly K n)) : List (Poly K n) :=
  (ps.flatMap fun p => derivatives p p.natDegree).dedup

omit [IsStrictOrderedRing K] in
private theorem original_mem {ps : List (Poly K n)} {p : Poly K n} (hp : p ∈ ps) :
    p ∈ liftTests ps := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨p,hp,self_mem ..⟩)

omit [IsStrictOrderedRing K] in
private theorem eval_height (x : Fin n → ℝ) (t : ℝ) (p : Poly K n) :
    Multi.evalHom model.hom (Fin.snoc x t) (show Multi K (n+1) from p) =
      (specialized model p x).eval t := by
  rw [Multi.evalHom_snoc, PolynomialData.evalHom_correct]

omit [IsStrictOrderedRing K] in
private theorem no_fence {ps : List (Poly K n)} (x : Fin n → ℝ) {a b : ℝ} (ab : a < b)
    (agree : SameSigns model (n := n+1) (liftTests ps) (Fin.snoc x a) (Fin.snoc x b))
    {q : Poly K n} (hq : q ∈ liftTests ps) (nz : specialized model q x ≠ 0) :
    ∀ z ∈ Icc a b, ¬(specialized model q x).IsRoot z := by
  obtain ⟨p,hp,hq'⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hq)
  have deg : (specialized model p x).natDegree ≤ p.natDegree := by
    rw [PolynomialData.natDegree_correct]; exact natDegree_map_le
  have signs := derivative_signs_between (model := model) x ab.le p.natDegree p deg (by
    intro f hf
    simpa only [eval_height] using agree f (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨p,hp,hf⟩)))
  intro z hz root
  have zero (u) (hu : u ∈ Icc a b) : (specialized model q x).IsRoot u := by
    have same := (signs q hq' u hu).trans (signs q hq' z hz).symm
    exact (side_congr same).2.1.mpr root
  exact nz (eq_zero_of_infinite_isRoot _ ((Icc_infinite ab).mono zero))

private theorem rank_of_gap (rs : List ℝ) {u v : ℝ} (lt : u < v)
    (gap : ∀ z ∈ rs, z ∉ Icc u v) : rowIndex rs u = rowIndex rs v := by
  have hu : u ∉ rs := fun hit => gap u hit (left_mem_Icc.mpr lt.le)
  have hv : v ∉ rs := fun hit => gap v hit (right_mem_Icc.mpr lt.le)
  have eq : rs.filter (fun z => decide (z < u)) = rs.filter (fun z => decide (z < v)) := by
    apply List.filter_congr
    intro z hz
    by_cases lower : z < u
    · simp [lower, lower.trans lt]
    · have upper : ¬z < v := fun h => gap z hz ⟨le_of_not_gt lower,h.le⟩
      simp [lower, upper]
  simp [rowIndex, countBelow, eq, hu, hv]

private theorem same_rank (b : ComputableCAD.Cell model n) (ps : List (Poly K n))
    (inv : b.Invariant (ComputableCAD.project (liftTests ps))) (x : b.carrier) (u v : ℝ)
    (agree : SameSigns model (n := n+1) (liftTests ps) (Fin.snoc x.val u) (Fin.snoc x.val v)) :
    let rs := sortedRoots (specialized model (stackSource b (liftTests ps)) x.val)
    rowIndex rs u = rowIndex rs v := by
  let rs := sortedRoots (specialized model (stackSource b (liftTests ps)) x.val)
  have ordered (a c : ℝ) (lt : a < c) (signs : SameSigns model (n := n+1) (liftTests ps)
      (Fin.snoc x.val a) (Fin.snoc x.val c)) : rowIndex rs a = rowIndex rs c := by
    apply rank_of_gap rs lt
    intro z hz hit
    have spec := stackSource_spec b (liftTests ps) inv x
    obtain ⟨q,hq,nz,root⟩ := (spec.2 z).mp ((mem_sortedRoots spec.1 z).mp hz)
    exact no_fence x.val lt signs hq nz z hit root
  rcases lt_trichotomy u v with lt | rfl | gt
  · exact ordered _ _ lt agree
  · rfl
  · exact (ordered _ _ gt (fun q hq => (agree q hq).symm)).symm

/-- At each coordinate include all vertical derivatives, and include the
    separating observations for their projection in the prefix coordinates. -/
def observations : (n : ℕ) → List (Multi K n) → List (Multi K n)
  | 0, _ => []
  | n+1, ps =>
    let ds := liftTests ps
    ds ++ (observations n (ComputableCAD.project ds)).map PolynomialData.constant

/-- Equal observations put the points in a common CAD cell on which all
    requested signs are invariant. The proof constructs only the common stack. -/
theorem common_cell (model : RealModel K) : ∀ (n : ℕ) (ps : List (Multi K n)) (a b : Fin n → ℝ),
    SameSigns model (observations n ps) a b →
    ∃ c : ComputableCAD.Cell model n, a ∈ c.carrier ∧ b ∈ c.carrier ∧ c.Invariant ps
  | 0, ps, a, b, _ => by
    refine ⟨origin model, mem_univ _, mem_univ _, ?_⟩
    intro x _ q _
    rw [ComputableCAD.Cell.sign_correct, Subsingleton.elim x (origin model).sample.value]
  | n+1, ps, a, b, agree => by
    let ds := liftTests (n := n) ps
    obtain ⟨x,u,rfl⟩ : ∃ x u, a = Fin.snoc x u := ⟨dropLast a,last a,(snoc_dropLast a).symm⟩
    obtain ⟨y,v,rfl⟩ : ∃ y v, b = Fin.snoc y v := ⟨dropLast b,last b,(snoc_dropLast b).symm⟩
    have lower : SameSigns model (observations n (ComputableCAD.project ds)) x y := by
      intro q hq
      have eq := agree (PolynomialData.constant q)
        (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
      have transport (z : Fin n → ℝ) (h : ℝ) :
          side (Multi.evalHom model.hom (Fin.snoc z h) (PolynomialData.constant q : Poly K n)) 0 =
            side (Multi.evalHom model.hom z q) 0 :=
        congrArg (side · 0) ((Multi.evalHom_snoc model.hom z h (PolynomialData.constant q)).trans
          (PolynomialData.evalHom_constant ..))
      exact (transport x u).symm.trans (eq.trans (transport y v))
    obtain ⟨base,hx,hy,inv⟩ := common_cell model n (ComputableCAD.project ds) x y lower
    let stack := ComputableCAD.lift base ds inv
    obtain ⟨c,⟨hc,ha⟩,_⟩ := stack.partition x hx u
    obtain ⟨w,hw⟩ := stack.surjects c hc y hy
    have rank := same_rank base ps inv ⟨y,hy⟩ w v (by
      intro q hq
      exact ((stack.invariant c hc _ hw q hq).trans (stack.invariant c hc _ ha q hq).symm).trans
        (agree q (List.mem_append_left _ hq)))
    refine ⟨c, ha, ?_, fun z hz q hq => stack.invariant c hc z hz q (original_mem hq)⟩
    change c ∈ List.ofFn _ at hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    change Fin.snoc y v ∈ (base.code.lift (stackSource base ds) i.val).carrier model
    change Fin.snoc y w ∈ (base.code.lift (stackSource base ds) i.val).carrier model at hw
    rw [Code.carrier_lift_snoc, realStack_rank] at hw ⊢
    exact ⟨hy, hw.2.imp_right (fun h => rank.symm.trans h)⟩

/-- A degree-d polynomial contributes at most d+1 signs at its level.
    This bound counts all contributions before constants and duplicates
    are removed. The recursive profiles use the projected derivatives. -/
def observationBound : (n : ℕ) → List (Multi K n) → ℕ
  | 0, _ => 0
  | n+1, ps => (ps.map fun p => p.natDegree+1).sum +
      observationBound n (ComputableCAD.project (liftTests ps))

omit [IsStrictOrderedRing K] in
private theorem derivatives_length (q : Poly K n) (k : ℕ) : (derivatives q k).length = k+1 := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => simp [derivatives, ih]

omit [IsStrictOrderedRing K] in
private theorem liftTests_length (ps : List (Poly K n)) :
    (liftTests ps).length ≤ (ps.map fun q => q.natDegree+1).sum := by
  apply (List.dedup_sublist _).length_le.trans
  induction ps with
  | nil => simp
  | cons p ps ih => simp [derivatives_length]

omit [IsStrictOrderedRing K] in
theorem observations_length : (n : ℕ) → (ps : List (Multi K n)) →
    (observations n ps).length ≤ observationBound n ps
  | 0, _ => le_rfl
  | n+1, ps => by
    dsimp only [observations, observationBound]
    erw [List.length_append, List.length_map]
    exact Nat.add_le_add (liftTests_length ps) (observations_length n _)

theorem eraseDups_length {A : Type} [BEq A] : (l : List A) → l.eraseDups.length ≤ l.length
  | [] => le_rfl
  | a::as => by
    rw [List.eraseDups_cons]
    exact Nat.succ_le_succ ((eraseDups_length _).trans (List.length_filter_le ..))
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- One list of polynomial signs determines the truth of all the formulas,
    including formulas with quantifiers and root-count predicates. -/
def formulaTests (fs : List (CADDecision.Prenex K n)) : List (Multi K n) :=
  ((observations n (fs.flatMap CADDecision.Prenex.projection)).filter
    (fun q => (Multi.constantValue q).isNone)).eraseDups

theorem formulaTests_correct (fs : List (CADDecision.Prenex K n)) {a b : Fin n → ℝ}
    (agree : SameSigns model (formulaTests fs) a b) (f : CADDecision.Prenex K n) (hf : f ∈ fs) :
    f.holds model a ↔ f.holds model b := by
  obtain ⟨c,ha,hb,inv⟩ := common_cell model n (fs.flatMap CADDecision.Prenex.projection) a b (by
    intro q hq
    cases eq : Multi.constantValue q with
    | some v => rw [Multi.constantValue_correct model.hom a q eq, Multi.constantValue_correct model.hom b q eq]
    | none => exact agree q (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hq, by simp [eq]⟩)))
  let plan := CADDecision.Prenex.compile model f
  have inputs : c.Invariant plan.tests := by
    rw [plan.specification]
    exact fun x hx q hq => inv x hx q (List.mem_flatMap.mpr ⟨f,hf,hq⟩)
  exact (plan.correct c inputs a ha).symm.trans (plan.correct c inputs b hb)

omit [IsStrictOrderedRing K] in
theorem formulaTests_bound (fs : List (CADDecision.Prenex K n)) :
    (formulaTests fs).eraseDups.length ≤ observationBound n (fs.flatMap CADDecision.Prenex.projection) :=
  (eraseDups_length _).trans ((eraseDups_length _).trans
    ((List.length_filter_le ..).trans (observations_length ..)))

end CertifiedTopology.SignDetermination
