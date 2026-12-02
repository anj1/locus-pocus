module

public import CertifiedTopology.StraightChartCoordinates

@[expose] public section

namespace CertifiedTopology.StraightAlgebraicSource

open ExecutableIsolation AlgebraicRoot AlgebraicField ComputableCAD StraightSpecialization

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

/-- Expand in positive distance from the endpoint, keeping both the center
and the height as polynomial variables over the original coefficient field. -/
def expansion (q : Poly K 1) (reverse : Bool) : Multi K 3 :=
  Multi.substitute (n := 2) (m := 3) q
    ![StraightChart.atParam (Multi.coordinate 0) reverse (Multi.coordinate 2), Multi.coordinate 1]

/-- Specialize the center, leaving the height polynomial over its exact extension. -/
def fiber (r : Root model) (a : Poly K 1) : PolynomialData (Number r) :=
  PolynomialData.mapData (Multi.evalHom (baseMap r) ![generator r]) a

def source (r : Root model) (q : Poly K 1) (reverse : Bool) : Source (Number r) :=
  (expansion q reverse).coefficients.map (fiber r)

private theorem fiber_correct (r : Root model) (a : Poly K 1) :
    (fiber r a).polynomial.map (realModel r).hom = specialized model a ![r.value] := by
  have base : ((realModel r).hom.comp (baseMap r)) = model.hom := by
    ext c
    simp [realModel_hom]
  have point : ((realModel r).hom ∘ (![generator r] : Fin 1 → Number r)) = ![r.value] := by
    ext i
    fin_cases i
    simp [realModel_hom]
  have hom : ((realModel r).hom.comp (Multi.evalHom (baseMap r) ![generator r])) =
      Multi.evalHom model.hom ![r.value] := by
    ext1 p
    change (realModel r).hom (Multi.evalHom (baseMap r) ![generator r] p) = _
    rw [Multi.evalHom_comp,base,point]
  change (PolynomialData.mapData _ a).polynomial.map _ = a.polynomial.map _
  rw [PolynomialData.polynomial_mapData,Polynomial.map_map,hom]

theorem eval_source (r : Root model) (q : Poly K 1) (reverse : Bool) (t z : ℝ) :
    eval (realModel r) (source r q reverse) t z =
      (specialized model q ![StraightChart.atParam r.value reverse t]).eval z := by
  let point : Fin 2 → ℝ := Fin.snoc (![r.value] : Fin 1 → ℝ) z
  have height (p : Poly K 1) : PolynomialData.evalHom (realModel r).hom z (fiber r p) =
      Multi.evalHom model.hom point (show Multi K 2 from p) := by
    rw [PolynomialData.evalHom_correct,fiber_correct,Multi.evalHom_snoc,PolynomialData.evalHom_correct]
  have dist (cs : List (Poly K 1)) :
      eval (realModel r) (cs.map (fiber r)) t z =
        DensePolynomial.eval₂ (Multi.evalHom model.hom point) t cs := by
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      change PolynomialData.evalHom (realModel r).hom z (fiber r a) +
        t * eval (realModel r) (cs.map (fiber r)) t z = _
      rw [height,ih]
      rfl
  let values : Fin 3 → ℝ := Fin.snoc point t
  have expanded : eval (realModel r) (source r q reverse) t z =
      Multi.evalHom model.hom values (expansion q reverse) := by
    apply (dist (expansion q reverse).coefficients).trans
    rw [Multi.evalHom_snoc]
    rfl
  let subst : Fin 2 → Multi K 3 :=
    ![StraightChart.atParam (Multi.coordinate 0) reverse (Multi.coordinate 2), Multi.coordinate 1]
  have coord : (fun i => Multi.evalHom model.hom values (subst i)) =
      Fin.snoc (![StraightChart.atParam r.value reverse t] : Fin 1 → ℝ) z := by
    ext i
    fin_cases i <;> cases reverse <;>
      simp [subst,StraightChart.atParam,values,point,Fin.snoc]
  rw [expanded]
  change Multi.evalHom model.hom values (Multi.substitute (n := 2) (m := 3) q subst) = _
  rw [Multi.substitute_correct model.hom (show Multi K 2 from q) subst,coord,Multi.evalHom_snoc,
    PolynomialData.evalHom_correct]

/-- Keep the original-field coefficient at the first order which survives
specialization. The test is exact even if the whole endpoint fiber vanishes. -/
def firstAt (r : Root model) : List (Poly K 1) → Poly K 1
  | [] => 0
  | a :: rest => if fiber r a = 0 then firstAt r rest else a

def candidateAt (r : Root model) (q : Poly K 1) (reverse : Bool) : Poly K 1 :=
  firstAt r (expansion q reverse).coefficients

private theorem fiber_firstAt (r : Root model) (cs : List (Poly K 1)) :
    fiber r (firstAt r cs) = candidate (cs.map (fiber r)) := by
  induction cs with
  | nil =>
    change PolynomialData.mapData _ 0 = 0
    apply PolynomialData.polynomial_injective
    simp
  | cons a cs ih =>
    by_cases h : fiber r a = 0
    · simpa [firstAt,h,candidate,StraightSpecialization.normalize] using ih
    · simp [firstAt,h,candidate,StraightSpecialization.normalize]

theorem specialized_candidateAt (r : Root model) (q : Poly K 1) (reverse : Bool) :
    specialized model (candidateAt r q reverse) ![r.value] =
      (candidate (source r q reverse)).polynomial.map (realModel r).hom := by
  exact (fiber_correct r (candidateAt r q reverse)).symm.trans
    (congrArg (fun p : PolynomialData (Number r) => p.polynomial.map (realModel r).hom)
      (fiber_firstAt r (expansion q reverse).coefficients))

end CertifiedTopology.StraightAlgebraicSource
