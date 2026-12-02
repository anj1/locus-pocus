module

public import CertifiedTopology.ExecutableIsolation
public import Mathlib.Analysis.Polynomial.SignRight

@[expose] public section

namespace CertifiedTopology.GermSign
open Polynomial SignType Filter
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Exact sign at a positive infinitesimal, read from the first nonzero
coefficient. This uses no rational subdivision and no real infinitesimal. -/
def positive : List K → SignType
  | [] => 0
  | a :: p => if a = 0 then positive p else sign a

private theorem sign_map (model : ExecutableIsolation.RealModel K) (a : K) :
    sign (model.hom a) = sign a := by
  simp only [sign_apply, ← map_zero model.hom, model.strictMono.lt_iff_lt]

private theorem signRight_X : Polynomial.signRight 0 (X : ℝ[X]) = 1 := by
  rw [Polynomial.signRight_of_eval_eq_zero (by simp), derivative_X]
  simpa using Polynomial.signRight_C 0 1

theorem positive_correct (model : ExecutableIsolation.RealModel K) (p : List K) :
    positive p = Polynomial.signRight 0 (ExecutableIsolation.realPoly model.hom p) := by
  induction p with
  | nil =>
    simp only [positive, ExecutableIsolation.realPoly, DensePolynomial.polynomial, Polynomial.map_zero]
    simpa only [Polynomial.C_0, sign_zero] using (Polynomial.signRight_C 0 0).symm
  | cons a p ih =>
    by_cases h : a = 0
    · subst a
      simp only [positive, if_pos rfl, ExecutableIsolation.realPoly,
        DensePolynomial.polynomial, map_add, Polynomial.map_C, map_zero,
        Polynomial.map_mul, Polynomial.map_X, zero_add]
      rw [Polynomial.signRight_mul, signRight_X, one_mul]
      exact ih
    · rw [positive, if_neg h, Polynomial.signRight_of_eval_ne_zero]
      · simpa [ExecutableIsolation.realPoly, DensePolynomial.polynomial] using (sign_map model a).symm
      · simpa [ExecutableIsolation.realPoly, DensePolynomial.polynomial] using
          ((map_ne_zero model.hom).mpr h)

/-- The executable sign agrees with every sufficiently small positive
ordinary specialization, including nullified constant coefficients. -/
theorem eventually_positive (model : ExecutableIsolation.RealModel K) (p : List K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      sign ((ExecutableIsolation.realPoly model.hom p).eval t) = positive p := by
  rw [positive_correct model]
  exact Polynomial.eventually_sign_eq_signRight 0 _

/-- Sign of a rational germ; the denominator's nonzero-germ obligation is
separate from computing the sign, so division by a nullified germ cannot
silently acquire a positive or negative label. -/
def rational (numerator denominator : List K) : Option SignType :=
  if positive denominator = 0 then none else some (positive numerator * positive denominator)

theorem rational_correct (model : ExecutableIsolation.RealModel K) (p q : List K)
    (s : SignType) (h : rational p q = some s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (ExecutableIsolation.realPoly model.hom q).eval t ≠ 0 ∧
      sign ((ExecutableIsolation.realPoly model.hom p).eval t /
        (ExecutableIsolation.realPoly model.hom q).eval t) = s := by
  unfold rational at h
  split at h
  · contradiction
  · rename_i nonzero
    have eq := Option.some.inj h
    filter_upwards [eventually_positive model p, eventually_positive model q] with t hp hq
    have ne : (ExecutableIsolation.realPoly model.hom q).eval t ≠ 0 := by
      intro hz
      apply nonzero
      rw [← hq, hz]
      simp
    have inv : sign (((ExecutableIsolation.realPoly model.hom q).eval t)⁻¹) =
        sign ((ExecutableIsolation.realPoly model.hom q).eval t) := by simp [sign_apply]
    exact ⟨ne, by simpa only [div_eq_mul_inv, sign_mul, inv, hp, hq] using eq⟩
/-- A guard against accidentally reusing real isolation for a non-Archimedean
coefficient field. Germ semantics must be supplied by its own interface. -/
theorem no_real_infinitesimal (model : ExecutableIsolation.RealModel K) (e : K)
    (positive : 0 < e) (small : ∀ q : ℚ, 0 < q → e < (q : K)) : False := by
  have he : 0 < model.hom e := by simpa only [map_zero] using model.strictMono positive
  obtain ⟨q,hq,qe⟩ := exists_rat_btwn he
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have upper := model.strictMono (small q hq')
  rw [map_ratCast] at upper
  exact (upper.trans qe).false

end CertifiedTopology.GermSign
