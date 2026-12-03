module

public import CertifiedTopology.CADArcCertificate

@[expose] public section

namespace CertifiedTopology.FixedBaseGerm
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

def firstSample (e : ExactPoint model 2) : ExactPoint model 1 :=
  ⟨e.field,e.model,e.coefficients,fun _ => e.point 0,e.compatible⟩

def expansion (q : Poly K 2) (reverse : Bool) : Multi K 4 :=
  Multi.substitute (n := 3) (m := 4) q
    ![Multi.coordinate 0,StraightChart.atParam (Multi.coordinate 1) reverse (Multi.coordinate 3),Multi.coordinate 2]

def source (e : ExactPoint model 2) (q : Poly K 2) (reverse : Bool) : StraightSpecialization.Source e.field :=
  (expansion q reverse).coefficients.map e.fiber

def firstAt (e : ExactPoint model 2) : List (Poly K 2) → Poly K 2
  | [] => 0
  | a :: rest => if e.fiber a = 0 then firstAt e rest else a

def candidateAt (e : ExactPoint model 2) (q : Poly K 2) (reverse : Bool) : Poly K 2 :=
  firstAt e (expansion q reverse).coefficients

theorem fiber_firstAt (e : ExactPoint model 2) (cs : List (Poly K 2)) :
    e.fiber (firstAt e cs) = StraightSpecialization.candidate (cs.map e.fiber) := by
  induction cs with
  | nil =>
    change PolynomialData.mapData _ 0 = 0
    apply PolynomialData.polynomial_injective
    simp
  | cons a cs ih =>
    by_cases h : e.fiber a = 0
    · simpa [firstAt,h,StraightSpecialization.candidate,StraightSpecialization.normalize] using ih
    · simp [firstAt,h,StraightSpecialization.candidate,StraightSpecialization.normalize]

theorem specialized_candidateAt (e : ExactPoint model 2) (q : Poly K 2) (reverse : Bool) :
    specialized model (candidateAt e q reverse) e.value =
      (StraightSpecialization.candidate (source e q reverse)).polynomial.map e.model.hom := by
  exact (e.fiber_correct (candidateAt e q reverse)).symm.trans
    (congrArg (fun p : PolynomialData e.field => p.polynomial.map e.model.hom)
      (fiber_firstAt e (expansion q reverse).coefficients))

theorem eval_source (e : ExactPoint model 2) (q : Poly K 2) (reverse : Bool) (t z : ℝ) :
    StraightSpecialization.eval e.model (source e q reverse) t z =
      (specialized model q ![e.value 0,StraightChart.atParam (e.value 1) reverse t]).eval z := by
  let point : Fin 3 → ℝ := Fin.snoc e.value z
  let values : Fin 4 → ℝ := Fin.snoc point t
  have height (p : Poly K 2) : PolynomialData.evalHom e.model.hom z (e.fiber p) =
      Multi.evalHom model.hom point (show Multi K 3 from p) := by
    have specialized : (e.fiber p).polynomial.map e.model.hom = ComputableCAD.specialized model p e.value :=
      e.fiber_correct p
    rw [PolynomialData.evalHom_correct,specialized,Multi.evalHom_snoc,PolynomialData.evalHom_correct]
  have dist (cs : List (Poly K 2)) :
      StraightSpecialization.eval e.model (cs.map e.fiber) t z =
        DensePolynomial.eval₂ (Multi.evalHom model.hom point) t cs := by
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      change PolynomialData.evalHom e.model.hom z (e.fiber a) +
        t * StraightSpecialization.eval e.model (cs.map e.fiber) t z = _
      rw [height,ih]
      rfl
  have expanded : StraightSpecialization.eval e.model (source e q reverse) t z =
      Multi.evalHom model.hom values (expansion q reverse) := by
    apply (dist (expansion q reverse).coefficients).trans
    rw [Multi.evalHom_snoc]
    rfl
  rw [expanded]
  change Multi.evalHom model.hom values (Multi.substitute (n := 3) (m := 4)
    (show Multi K 3 from q) _) = _
  rw [Multi.substitute_correct]
  have coordinates : (fun i => Multi.evalHom model.hom values
      (![Multi.coordinate 0,StraightChart.atParam (Multi.coordinate 1) reverse (Multi.coordinate 3),Multi.coordinate 2] i)) =
      Fin.snoc (![e.value 0,StraightChart.atParam (e.value 1) reverse t] : Fin 2 → ℝ) z := by
    ext i
    fin_cases i <;> cases reverse <;> simp [values,point,StraightChart.atParam,Multi.eval_coordinate,Fin.snoc]
  rw [coordinates,Multi.evalHom_snoc,PolynomialData.evalHom_correct]

end CertifiedTopology.FixedBaseGerm
