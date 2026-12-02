module

public import CertifiedTopology.StraightLiftGeometry

@[expose] public section

namespace CertifiedTopology.StraightChart
open Set Filter ExecutableIsolation CylindricalData ComputableCAD
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A positive distance from a finite endpoint, measured toward the base cell. -/
def atParam {R : Type} [Add R] [Sub R] (center : R) (reverse : Bool) (t : R) : R :=
  if reverse then center - t else center + t

def parameter {R : Type} [Sub R] (center : R) (reverse : Bool) (x : R) : R :=
  if reverse then center - x else x - center

@[simp] theorem atParam_zero (center : ℝ) (reverse : Bool) : atParam center reverse 0 = center := by
  cases reverse <;> simp [atParam]

private noncomputable def plane (center : ℝ) (reverse : Bool) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun x := (atParam center reverse x.1, x.2)
  invFun x := (parameter center reverse x.1, x.2)
  left_inv := by rintro ⟨t,z⟩; cases reverse <;> simp [atParam,parameter]
  right_inv := by rintro ⟨x,z⟩; cases reverse <;> simp [atParam,parameter]
  continuous_toFun := by cases reverse <;> dsimp [atParam] <;> fun_prop
  continuous_invFun := by cases reverse <;> dsimp [parameter] <;> fun_prop

/-- Pull back both section and sector carriers. Reversing the base preserves
the order of the height roots and hence the existing CAD row number. -/
theorem trace_at_endpoint {m : ℕ} (center : ℝ) (reverse : Bool) (base : Set ℝ)
    (roots : Fin m → ℝ → ℝ) (shape : Slice (Fin m)) (z : ℝ) :
    (0,z) ∈ closure (StackTraceForms.sliceCarrier (atParam center reverse ⁻¹' base)
        (fun i t => roots i (atParam center reverse t)) shape) ↔
      (center,z) ∈ closure (StackTraceForms.sliceCarrier base roots shape) := by
  let e := plane center reverse
  have preimage : StackTraceForms.sliceCarrier (atParam center reverse ⁻¹' base)
      (fun i t => roots i (atParam center reverse t)) shape =
      e ⁻¹' StackTraceForms.sliceCarrier base roots shape := by
    ext p
    obtain ⟨t,h⟩ := p
    cases shape with
    | sectionAt i => rfl
    | sector lo hi =>
      cases lo <;> cases hi <;>
        simp [StackTraceForms.sliceCarrier,StackTraceGeometry.sector,e,plane]
  rw [preimage, ← Homeomorph.preimage_closure]
  change (atParam center reverse 0,z) ∈ closure (StackTraceForms.sliceCarrier base roots shape) ↔ _
  rw [atParam_zero]

/-- Change the base coordinate of a lifted height polynomial, leaving its
height variable untouched. -/
def pullback (center : K) (reverse : Bool) (q : Poly K 1) : Poly K 1 :=
  Multi.substitute (n := 2) (m := 2) q
    ![atParam (Multi.constant center) reverse (Multi.coordinate 0), Multi.coordinate 1]

omit [IsStrictOrderedRing K] in
theorem specialized_pullback (model : RealModel K) (center : K) (reverse : Bool)
    (q : Poly K 1) (t : ℝ) :
    specialized model (pullback center reverse q) ![t] =
      specialized model q ![atParam (model.hom center) reverse t] := by
  have eval (p : Poly K 1) (x z : ℝ) : (specialized model p ![x]).eval z =
      Multi.evalHom model.hom (![x,z] : Fin 2 → ℝ) (show Multi K 2 from p) := by
    have pair : Fin.snoc (![x] : Fin 1 → ℝ) z = (![x,z] : Fin 2 → ℝ) := by
      ext i
      fin_cases i <;> simp [Fin.snoc]
    rw [← pair,Multi.evalHom_snoc]
    exact (PolynomialData.evalHom_correct _ _ _).symm
  apply Polynomial.funext
  intro z
  let qs : Fin 2 → Multi K 2 :=
    ![atParam (Multi.constant center) reverse (Multi.coordinate 0), Multi.coordinate 1]
  rw [eval,eval]
  change Multi.evalHom model.hom ![t,z] (Multi.substitute (n := 2) (m := 2) q qs) =
    Multi.evalHom model.hom ![atParam (model.hom center) reverse t,z] (show Multi K 2 from q)
  rw [Multi.substitute_correct model.hom (show Multi K 2 from q) qs]
  have coords : (fun i : Fin 2 => Multi.evalHom model.hom ![t,z] (qs i)) =
      ![atParam (model.hom center) reverse t,z] := by
    ext i
    fin_cases i <;> cases reverse <;> simp [qs,atParam]
  rw [coords]

/-- The candidate polynomial can live over an exact extension containing the
endpoint. Its root equations and the fence counts identify the closure of
the original row over the original coefficient field. -/
theorem row_of_counts {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    {model : RealModel K} {endpointModel : RealModel E} {p : StraightSpecialization.Source E}
    (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (center : ℝ) (reverse : Bool)
    (fences : CandidateFences.System endpointModel p) (counts : Vector ℕ (fences.roots.length + 1))
    (checked : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, counts.get i =
      countBelow (sortedRoots (specialized model (stackSource b ps) ![atParam center reverse t]))
        (fences.cuts.get i : ℝ))
    (eval_source : ∀ t h, StraightSpecialization.eval endpointModel p t h =
      (specialized model (stackSource b ps) ![atParam center reverse t]).eval h)
    (positive : ∀ t, ![atParam center reverse t] ∈ b.carrier → 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ![atParam center reverse t] ∈ b.carrier)
    {m : ℕ} (roots : Fin m → ℝ → ℝ) (stack : ∀ x, ![x] ∈ b.carrier →
      List.ofFn (fun i => roots i x) = sortedRoots (specialized model (stackSource b ps) ![x]))
    (row : Fin (2*m+1)) (z : ℝ) :
    (StackTraceForms.rowFormula fences (StackTraceForms.tagsFromCounts fences counts m) row).holds
      endpointModel ![z] ↔ ![center,z] ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model) := by
  let x := atParam center reverse
  let base : Set ℝ := {u | ![u] ∈ b.carrier}
  let r (i : Fin m) (t : ℝ) := roots i (x t)
  have sorted : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      List.ofFn (fun i => r i t) = sortedRoots (specialized model (stackSource b ps) ![x t]) :=
    germ.mono fun t ht => stack _ ht
  have equations : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      StraightSpecialization.eval endpointModel p t (r i t) = 0 := by
    filter_upwards [sorted,germ] with t hs ht i
    rw [eval_source]
    apply (mem_sortedRoots (stackSource_spec b ps inv ⟨_,ht⟩).1 _).mp
    rw [← hs]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have localTrace := StackTraceForms.rows_fromCounts_correct fences counts (x ⁻¹' base)
    positive germ r equations (sorted.mono fun t ht => by rw [ht]; exact sortedRoots_order _) (by
      filter_upwards [sorted,checked] with t hs hc i
      rw [hs]
      exact hc i) row z
  rw [StraightLiftCertificate.row_carrier b (stackSource b ps) roots stack row,
    ← Homeomorph.preimage_closure]
  exact localTrace.trans (trace_at_endpoint center reverse base roots _ z)

end CertifiedTopology.StraightChart
