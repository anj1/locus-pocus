module

public import CertifiedTopology.GermSign

@[expose] public section

namespace CertifiedTopology.NestedGermSign
open Polynomial Filter SignType ExecutableIsolation
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Outer list indices are powers of ε. Each coefficient is a polynomial
in δ. Thus ε is infinitesimal relative to every positive power of δ. -/
def positive : List (List K) → SignType
  | [] => 0
  | a :: rest => if GermSign.positive a = 0 then positive rest else GermSign.positive a

/-- Evaluate the coefficients in the ordinary outer parameter δ; ε is
still a formal polynomial variable. -/
noncomputable def coefficients (model : RealModel K) (p : List (List K)) (delta : ℝ) : List ℝ :=
  p.map fun a => (realPoly model.hom a).eval delta

noncomputable def eval (model : RealModel K) (p : List (List K)) (delta epsilon : ℝ) : ℝ :=
  (DensePolynomial.polynomial (coefficients model p delta)).eval epsilon

theorem coefficients_sign (model : RealModel K) (p : List (List K)) :
    ∀ᶠ delta in 𝓝[>] (0 : ℝ), GermSign.positive (coefficients model p delta) = positive p := by
  induction p with
  | nil => exact Filter.Eventually.of_forall fun _ => rfl
  | cons a rest ih =>
    filter_upwards [GermSign.eventually_positive model a,ih] with delta ha hr
    simp only [coefficients,List.map_cons,GermSign.positive,positive]
    by_cases h : GermSign.positive a = 0
    · have zero : (realPoly model.hom a).eval delta = 0 := by
        exact sign_eq_zero_iff.mp (ha.trans h)
      simp only [zero,ite_true,h]
      exact hr
    · have nonzero : (realPoly model.hom a).eval delta ≠ 0 := by
        intro zero
        apply h
        rw [← ha,zero,sign_zero]
      simp only [nonzero,h,ite_false]
      exact ha

private theorem signRight_X : Polynomial.signRight 0 (X : ℝ[X]) = 1 := by
  rw [Polynomial.signRight_of_eval_eq_zero (by simp),derivative_X]
  simpa using Polynomial.signRight_C 0 1

private theorem real_positive (p : List ℝ) :
    GermSign.positive p = Polynomial.signRight 0 (DensePolynomial.polynomial p) := by
  induction p with
  | nil => simpa [GermSign.positive,DensePolynomial.polynomial] using (Polynomial.signRight_C 0 0).symm
  | cons a p ih =>
    by_cases h : a = 0
    · subst a
      simp only [GermSign.positive,ite_true,DensePolynomial.polynomial,C_0,zero_add]
      rw [Polynomial.signRight_mul,signRight_X,one_mul]
      exact ih
    · rw [GermSign.positive,ite_eq_right h,Polynomial.signRight_of_eval_ne_zero]
      · simp [DensePolynomial.polynomial]
      · simpa [DensePolynomial.polynomial] using h

/-- Correctness uses nested eventual quantification. A single ordinary
radius cannot replace this order of quantifiers. -/
theorem eventually_positive (model : RealModel K) (p : List (List K)) :
    ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      sign (eval model p delta epsilon) = positive p := by
  filter_upwards [coefficients_sign model p] with delta hd
  have inner := Polynomial.eventually_sign_eq_signRight 0 (DensePolynomial.polynomial (coefficients model p delta))
  rw [← real_positive,hd] at inner
  exact inner

/-- Denominator nullification is checked at both scales. -/
def rational (numerator denominator : List (List K)) : Option SignType :=
  if positive denominator = 0 then none else some (positive numerator * positive denominator)

theorem rational_correct (model : RealModel K) (p q : List (List K))
    (s : SignType) (checked : rational p q = some s) :
    ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ᶠ epsilon in 𝓝[>] (0 : ℝ),
      eval model q delta epsilon ≠ 0 ∧
        sign (eval model p delta epsilon / eval model q delta epsilon) = s := by
  unfold rational at checked
  split at checked
  · contradiction
  · rename_i nonzero
    have eq := Option.some.inj checked
    filter_upwards [eventually_positive model p,eventually_positive model q] with delta hp hq
    filter_upwards [hp,hq] with epsilon hp hq
    have nz : eval model q delta epsilon ≠ 0 := by
      intro zero
      apply nonzero
      rw [← hq,zero,sign_zero]
    refine ⟨nz,?_⟩
    have inv : sign ((eval model q delta epsilon)⁻¹) = sign (eval model q delta epsilon) := by simp [sign_apply]
    simpa only [div_eq_mul_inv,sign_mul,inv,hp,hq] using eq

end CertifiedTopology.NestedGermSign
