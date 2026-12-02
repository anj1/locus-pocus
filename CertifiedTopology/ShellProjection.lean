module

public import CertifiedTopology.ShellTrace
public import CertifiedTopology.StraightSpecialization

@[expose] public section

namespace CertifiedTopology.ShellProjection
open ExecutableIsolation ComputableCAD CylindricalData
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Output variable order is ε, height, angle. Eliminating the last
coordinate therefore retains just the shell radius and ordinary height. -/
def sideCoordinates (b : Fin 2 → K) (s : Fin 4) : Fin 3 → Multi K 3 :=
  let e := Multi.coordinate (0 : Fin 3)
  let z := Multi.coordinate (1 : Fin 3)
  let a := Multi.coordinate (2 : Fin 3)
  ![![Multi.constant (b 0)+e,Multi.constant (b 1)+a,z],
    ![Multi.constant (b 0)-e,Multi.constant (b 1)+a,z],
    ![Multi.constant (b 0)+a,Multi.constant (b 1)+e,z],
    ![Multi.constant (b 0)+a,Multi.constant (b 1)-e,z]] s

def substitute (b : Fin 2 → K) (s : Fin 4) (p : Multi K 3) : Multi K 3 :=
  Multi.substitute p (sideCoordinates b s)

theorem substitute_correct (model : RealModel K) (b : Fin 2 → K)
    (s : Fin 4) (p : Multi K 3) (epsilon angle height : ℝ) :
    Multi.evalHom model.hom ![epsilon,height,angle] (substitute b s p) =
      Multi.evalHom model.hom (ShellTrace.side (model.hom ∘ b) epsilon angle height s) p := by
  rw [substitute,Multi.substitute_correct]
  congr 2
  funext i
  fin_cases s <;> fin_cases i <;>
    simp [sideCoordinates,ShellTrace.side,Function.comp_def,Multi.eval_coordinate]

/-- Include angular endpoints and all original polynomial tests. The CAD
projection retains degree/nullification tests, not only generic resultants. -/
def angularTests (b : Fin 2 → K) (s : Fin 4) (tests : List (Multi K 3)) : List (Poly K 2) :=
  let e := Multi.coordinate (0 : Fin 3)
  let a := Multi.coordinate (2 : Fin 3)
  [a-e,a+e] ++ tests.map (substitute b s)

def projectSide (b : Fin 2 → K) (s : Fin 4) (tests : List (Multi K 3)) : List (Multi K 2) :=
  ComputableCAD.project (angularTests b s tests)

/-- Normalize each nonzero height projection separately. Extra candidates
are deduplicated exactly; a nullified endpoint polynomial is not discarded
before removal of its common ε power. -/
def candidatePolynomials (projection : List (Multi K 2)) : List (PolynomialData K) :=
  (projection.filterMap fun p =>
    let source := StraightSpecialization.fromHeight p
    if (StraightSpecialization.normalize source).2 = [] then none
    else some (StraightSpecialization.candidate source)).dedup

def candidateHeights (model : RealModel K) (projection : List (Multi K 2)) : List (AlgebraicRoot.Root model) :=
  AlgebraicRoot.unionRoots model ((candidatePolynomials projection).map PolynomialData.coefficients)

/-- The algebraic part of endpoint completeness: every bounded limiting
root of every nonzero projection polynomial is among these candidates.
The trace-endpoint theorem additionally needs angular sweep coverage. -/
theorem finite_root_candidate (model : RealModel K) (projection : List (Multi K 2))
    (p : Multi K 2) (hp : p ∈ projection)
    (nonempty : (StraightSpecialization.normalize (StraightSpecialization.fromHeight p)).2 ≠ [])
    (z : ℝ → ℝ) (height : ℝ)
    (equations : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      StraightSpecialization.eval model (StraightSpecialization.fromHeight p) t (z t) = 0)
    (limit : Filter.Tendsto z (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds height)) :
    ∃ r ∈ candidateHeights model projection, r.value = height := by
  have root := StraightSpecialization.finite_limit_candidate model
    (StraightSpecialization.fromHeight p) (fun t => t) z height
    (Filter.tendsto_id'.mpr nhdsWithin_le_nhds) limit
    (show ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ≠ 0 from by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ne_of_gt ht) equations
  have polynomial : StraightSpecialization.candidate (StraightSpecialization.fromHeight p) ∈
      candidatePolynomials projection := by
    simp only [candidatePolynomials,List.mem_dedup,List.mem_filterMap]
    exact ⟨p,hp,by simp [nonempty]⟩
  have nonzero : realPoly model.hom
      (StraightSpecialization.candidate (StraightSpecialization.fromHeight p)).coefficients ≠ 0 := by
    rw [ne_eq,realPoly,Polynomial.map_eq_zero_iff model.hom.injective]
    intro zero
    apply StraightSpecialization.head_nonzero _ nonempty
    apply PolynomialData.polynomial_injective
    rw [PolynomialData.polynomial_zero]
    exact zero
  change ∃ r ∈ AlgebraicRoot.unionRoots model
    ((candidatePolynomials projection).map PolynomialData.coefficients), r.value = height
  rw [← List.mem_map]
  apply (AlgebraicRoot.unionRoots_spec model _).2 height |>.mpr
  refine ⟨_,List.mem_map.mpr ⟨_,polynomial,rfl⟩,nonzero,?_⟩
  simpa only [PolynomialData.evalHom_correct,PolynomialData.polynomial,realPoly,Polynomial.IsRoot.def] using root

end CertifiedTopology.ShellProjection
