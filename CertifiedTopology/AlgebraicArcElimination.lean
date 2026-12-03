module

public import CertifiedTopology.ProjectionFactors
public import CertifiedTopology.StraightSpecialization

@[expose] public section

namespace CertifiedTopology.AlgebraicArcElimination
open ExecutableIsolation ComputableCAD
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Elimination order is parameter, height, algebraic arc coordinate. -/
def curve (q : Multi K 2) : Poly K 2 :=
  Multi.substitute (n := 2) (m := 3) q ![Multi.coordinate 0,Multi.coordinate 2]

def height (p : Multi K 3) : Poly K 2 :=
  Multi.substitute (n := 3) (m := 3) p ![Multi.coordinate 0,Multi.coordinate 2,Multi.coordinate 1]

/-- Fraction-free Euclidean rows retain a checkable Bezout identity. -/
structure Row (K : Type) [Field K] [LinearOrder K] where
  value : PolynomialData (Multi K 2)
  left : PolynomialData (Multi K 2)
  right : PolynomialData (Multi K 2)

def cancel (f g : Row K) : Row K :=
  let a := PolynomialData.constant (g.value.coefficient g.value.natDegree)
  let b := ProjectionData.term (f.value.natDegree-g.value.natDegree)
    (f.value.coefficient f.value.natDegree)
  ⟨a*f.value-b*g.value,a*f.left-b*g.left,a*f.right-b*g.right⟩

def remainder (g : Row K) : ℕ → Row K → Row K
  | 0, f => f
  | fuel+1, f =>
    if f.value = 0 || f.value.natDegree < g.value.natDegree then f
    else remainder g fuel (cancel f g)

def euclid : ℕ → Row K → Row K → Row K
  | 0, f, _ => f
  | fuel+1, f, g =>
    if g.value = 0 then f
    else euclid fuel g (remainder g (f.value.natDegree+1) f)

/-- The checker verifies the final polynomial identity directly. A zero
eliminant never supplies a finite candidate set. -/
structure BezoutCertificate (q : Multi K 2) (p : Multi K 3) where
  polynomial : Multi K 2
  nonzero : polynomial ≠ 0
  identity : ∃ a b : Poly K 2,
    a*curve q+b*height p = PolynomialData.constant polynomial

def bezout (q : Multi K 2) (p : Multi K 3) : Option (BezoutCertificate q p) := by
  let f := curve q
  let g := height p
  let result := euclid (f.natDegree+g.natDegree+3) ⟨f,1,0⟩ ⟨g,0,1⟩
  let r := result.value.coefficient 0
  if nonzero : r ≠ 0 then
    if checked : result.left*f+result.right*g = PolynomialData.constant r then
      exact some ⟨r,nonzero,result.left,result.right,checked⟩
    else exact none
  else exact none

theorem bezout_root (model : RealModel K) {q : Multi K 2} {p : Multi K 3}
    (cert : BezoutCertificate q p) (t y z : ℝ)
    (onArc : Multi.evalHom model.hom ![t,y] q = 0)
    (onHeight : Multi.evalHom model.hom ![t,y,z] p = 0) :
    Multi.evalHom model.hom ![t,z] cert.polynomial = 0 := by
  obtain ⟨a,b,identity⟩ := cert.identity
  let ev := PolynomialData.evalHom (Multi.evalHom model.hom ![t,z]) y
  have value := congrArg ev identity
  have arc : Multi.evalHom model.hom ![t,z,y] (show Multi K 3 from curve q) = 0 := by
    rw [curve,Multi.substitute_correct]
    have coordinates : (fun i => Multi.evalHom model.hom ![t,z,y]
        (![Multi.coordinate 0,Multi.coordinate 2] i : Multi K 3)) = ![t,y] := by
      ext i; fin_cases i <;> simp [Multi.eval_coordinate]
    rw [coordinates]
    exact onArc
  have source : Multi.evalHom model.hom ![t,z,y] (show Multi K 3 from height p) = 0 := by
    rw [height,Multi.substitute_correct]
    have coordinates : (fun i => Multi.evalHom model.hom ![t,z,y]
        (![Multi.coordinate 0,Multi.coordinate 2,Multi.coordinate 1] i : Multi K 3)) = ![t,y,z] := by
      ext i; fin_cases i <;> simp [Multi.eval_coordinate]
    rw [coordinates]
    exact onHeight
  have arc' : ev (curve q) = 0 := arc
  have source' : ev (height p) = 0 := source
  simp only [map_add,map_mul,arc',source',mul_zero,add_zero] at value
  have constant : ev (PolynomialData.constant cert.polynomial) =
      Multi.evalHom model.hom ![t,z] cert.polynomial :=
    PolynomialData.evalHom_constant _ _ _
  rw [constant] at value
  exact value.symm

/-- Remove factors on which the entire height polynomial vanishes. Such
factors cannot contain the selected arc of a non-nullified lifted source.
The implication, rather than an unproved factorization algorithm, is kept
as the certificate's trust boundary. -/
structure Reduction (q : Multi K 2) (p : Multi K 3) where
  polynomial : Multi K 2
  valid : ∀ (model : RealModel K) (x : Fin 2 → ℝ),
    specialized model (show Poly K 2 from p) x ≠ 0 →
    Multi.evalHom model.hom x q = 0 → Multi.evalHom model.hom x polynomial = 0

theorem factor_valid (q g r : Multi K 2) (p h : Multi K 3)
    (base : q = g*r)
    (source : (show Poly K 2 from p) = PolynomialData.constant g * (show Poly K 2 from h)) :
    ∀ (model : RealModel K) (x : Fin 2 → ℝ),
      specialized model (show Poly K 2 from p) x ≠ 0 →
      Multi.evalHom model.hom x q = 0 → Multi.evalHom model.hom x r = 0 := by
  intro model x nonzero onArc
  have nonzeroFactor : Multi.evalHom model.hom x g ≠ 0 := by
    intro zero
    apply nonzero
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_zero]
    have evaluated := congrArg (PolynomialData.evalHom (Multi.evalHom model.hom x) z) source
    rw [map_mul,PolynomialData.evalHom_constant,zero,zero_mul] at evaluated
    exact (PolynomialData.evalHom_correct _ _ (show Poly K 2 from p)).symm.trans evaluated
  rw [base,map_mul] at onArc
  exact (mul_eq_zero.mp onArc).resolve_left nonzeroFactor

def reduce : ℕ → (q : Multi K 2) → (p : Multi K 3) → Reduction q p
  | 0, q, _ => ⟨q,fun _ _ _ h => h⟩
  | fuel+1, q, p => by
    let g := p.coefficients.foldl ProjectionFactors.gcd q
    match ProjectionFactors.divide q g, ProjectionFactors.divide p (show Multi K 3 from PolynomialData.constant g) with
    | some r, some h =>
      if base : q = g*r then
        if source : (show Poly K 2 from p) = PolynomialData.constant g * (show Poly K 2 from h) then
          if smaller : r.natDegree < q.natDegree then
            let rest := reduce fuel r p
            exact ⟨rest.polynomial,fun model x nz root =>
              rest.valid model x nz (factor_valid q g r p h base source model x nz root)⟩
          else exact ⟨q,fun _ _ _ root => root⟩
        else exact ⟨q,fun _ _ _ root => root⟩
      else exact ⟨q,fun _ _ _ root => root⟩
    | _, _ => exact ⟨q,fun _ _ _ root => root⟩

structure Certificate (q : Multi K 2) (p : Multi K 3) where
  reduced : Reduction q p
  eliminant : BezoutCertificate reduced.polynomial p

def produce (q : Multi K 2) (p : Multi K 3) : Option (Certificate q p) := do
  let reduced := reduce (q.natDegree+1) q p
  let eliminant ← bezout reduced.polynomial p
  return ⟨reduced,eliminant⟩

theorem root (model : RealModel K) {q : Multi K 2} {p : Multi K 3}
    (cert : Certificate q p) (t y z : ℝ)
    (nonzero : specialized model (show Poly K 2 from p) ![t,y] ≠ 0)
    (onArc : Multi.evalHom model.hom ![t,y] q = 0)
    (onHeight : Multi.evalHom model.hom ![t,y,z] p = 0) :
    Multi.evalHom model.hom ![t,z] cert.eliminant.polynomial = 0 :=
  bezout_root model cert.eliminant t y z (cert.reduced.valid model ![t,y] nonzero onArc) onHeight

end CertifiedTopology.AlgebraicArcElimination
