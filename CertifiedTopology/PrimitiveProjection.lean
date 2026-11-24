module

public import CertifiedTopology.ProjectionFactors
public import CertifiedTopology.PrunedProjection

@[expose] public section

namespace CertifiedTopology.PrimitiveProjection

open Polynomial Quartic ProjectionData

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

abbrev Poly (K : Type) [Field K] [DecidableEq K] (n : ℕ) := PolynomialData (Multi K n)

def known (c : Multi K n) : Option Bool :=
  (Multi.constantValue c).map (fun a => decide (a = 0))

/-- Intersect univariate exceptional conditions by Euclidean division. -/
def branchTest : {n : ℕ} → Multi K n → Multi K n → Multi K n
  | 1, m, c => if m = 0 then c else
      PolynomialData.ofCoefficients (DensePolynomial.gcd (R := K) m.coefficients c.coefficients)
  | _, _, c => c

/-- On a univariate exceptional branch work modulo the polynomial known to vanish. -/
def uniResidue (m c : PolynomialData K) : PolynomialData K :=
  if m = 0 ∨ c.coefficients.length < m.coefficients.length then c
  else PolynomialData.ofCoefficients (DensePolynomial.divmod c.coefficients m.coefficients).2

def residue : {n : ℕ} → (m c : Multi K n) → Multi K n
  | 1, m, c => uniResidue (K := K) m c
  | _, _, c => c

def reduced (m : Multi K n) (f : Poly K n) : Poly K n :=
  if m = 0 then f else PolynomialData.ofCoefficients (f.coefficients.map (residue m))

def removeContent (r : Poly K n) :
    Option {v : Multi K n × Poly K n // PolynomialData.constant v.1 * v.2 = r} := do
  if r = 0 then none else
    let c := ProjectionFactors.content ProjectionFactors.gcd r
    let c := if (Multi.constantValue c).isSome then
      Multi.constant (n := n) (Multi.leadingScalar (n := n+1) r) else c
    if c = 0 ∨ c = 1 then none else
      let cs ← r.coefficients.mapM (fun a => ProjectionFactors.divide a c)
      let h := PolynomialData.ofCoefficients cs
      if eq : PolynomialData.constant c * h = r then some ⟨(c,h),eq⟩ else none

/-- A zero content nullifies the remainder. Its primitive part may replace it only
    on the nonzero branch. All degree drops are evaluated on their own branch. -/
def gcdProgram : ℕ → Multi K n → Poly K n → Poly K n → Decision (Multi K n) (Poly K n)
  | 0, _, f, g => pruneGCD known f f.natDegree g.natDegree g
  | fuel+1, m, f, g =>
    if g = 0 then .leaf f else
    let d := g.natDegree
    let c := g.coefficient d
    let cut := branchTest m c
    guard known cut
      (fun _ => gcdProgram fuel cut (reduced cut f) (reduced cut (ProjectionData.dropTerm g d)))
      (fun _ => if d = 0 then .leaf 1 else
        let r := reduced m (ProjectionData.pseudoRemainder d g (f.natDegree+1-d) f)
        match removeContent r with
        | none => gcdProgram fuel m g r
        | some v => guard known (branchTest m v.val.1) (fun _ => .leaf g) (fun _ => gcdProgram fuel m g v.val.2))

def gcd (f g : Poly K n) := gcdProgram (g.natDegree+2) 0 f g

/-- A degree drop forces every discarded coefficient to vanish. Intersect
    these equations before exploring the lower-degree squarefree computation. -/
def degreeModulus (p : Poly K n) (d : ℕ) :=
  (List.range (p.natDegree-d)).foldl
    (fun m i => branchTest m (p.coefficient (d+1+i))) 0

def squarefree (f : Poly K n) : Decision (Multi K n) (FiberData (Multi K n)) :=
  (pruneDegree known f.natDegree f).bind fun
    | none => .leaf .line
    | some (_, 0) => .leaf .empty
    | some (g, d+1) =>
      let m := degreeModulus f (d+1)
      guard known m (fun _ =>
        (gcdProgram (d+2) m (reduced m g) (reduced m g.derivative)).bind fun h =>
          (pruneDegree known h.natDegree h).bind (squarefreeLeaf g d)) (fun _ => .leaf .empty)

def fiber (f g : Poly K n) := (gcd f g).bind squarefree

section Correct

variable {F : Type} [Field F] [DecidableEq F] (φ : Multi K n →+* F)
variable (sound : ∀ c b, known c = some b → (φ c = 0 ↔ b = true))

omit [DecidableEq F] in
private theorem mapped_division (ev : PolynomialData K →+* F) (m c : List K) :
    ev (PolynomialData.ofCoefficients m) =
      ev (PolynomialData.ofCoefficients (DensePolynomial.divmod m c).1) *
      ev (PolynomialData.ofCoefficients c) + ev (PolynomialData.ofCoefficients (DensePolynomial.divmod m c).2) := by
  rw [← map_mul, ← map_add]
  apply congrArg ev
  apply PolynomialData.polynomial_injective
  simpa only [PolynomialData.polynomial_plus,PolynomialData.polynomial_times,PolynomialData.polynomial_ofCoefficients]
    using (DensePolynomial.divmod_spec m c).1

omit [DecidableEq F] in
private theorem commonZero_spec (ev : PolynomialData K →+* F) (m c : List K) :
    ev (PolynomialData.ofCoefficients (DensePolynomial.gcd m c)) = 0 ↔
      ev (PolynomialData.ofCoefficients m) = 0 ∧ ev (PolynomialData.ofCoefficients c) = 0 := by
  rw [DensePolynomial.gcd]
  split
  · rename_i hz
    have he (p : List K) : PolynomialData.ofCoefficients (DensePolynomial.trim p) =
        PolynomialData.ofCoefficients p := PolynomialData.polynomial_injective (by simp)
    have hc : PolynomialData.ofCoefficients c = 0 := PolynomialData.polynomial_injective (by
      simpa only [PolynomialData.polynomial_ofCoefficients,PolynomialData.polynomial_zero] using
        (DensePolynomial.trim_eq_nil c).mp hz)
    simp [he,hc]
  · rw [commonZero_spec ev c]
    have eq := mapped_division ev m c
    constructor
    · rintro ⟨hc,hr⟩
      exact ⟨by simpa [hc,hr] using eq,hc⟩
    · rintro ⟨hm,hc⟩
      exact ⟨hc,by simpa [hm,hc] using eq.symm⟩
termination_by (DensePolynomial.trim c).length
decreasing_by exact (DensePolynomial.divmod_spec m c).2.resolve_left (by assumption)

omit [DecidableEq F] in
private theorem branchTest_spec {k : ℕ} (ev : Multi K k →+* F) (m c : Multi K k)
    (hm : ev m = 0) : ev (branchTest m c) = 0 ↔ ev c = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | succ => rfl
    | zero =>
      have H (m c : PolynomialData K) (ev : PolynomialData K →+* F) (hm : ev m = 0) :
          ev (if m = 0 then c else PolynomialData.ofCoefficients (DensePolynomial.gcd m.coefficients c.coefficients)) = 0 ↔
          ev c = 0 := by
        split
        · rfl
        · rw [commonZero_spec]
          have eta (p : PolynomialData K) : PolynomialData.ofCoefficients p.coefficients = p :=
            PolynomialData.polynomial_injective (PolynomialData.polynomial_ofCoefficients _)
          simp [eta, hm]
      exact H m c ev hm

omit [DecidableEq F] in
private theorem uniResidue_sound (ev : PolynomialData K →+* F) (m c : PolynomialData K)
    (hm : ev m = 0) : ev (uniResidue m c) = ev c := by
  unfold uniResidue
  split
  · rfl
  · let qr := DensePolynomial.divmod c.coefficients m.coefficients
    have eq : c = PolynomialData.ofCoefficients qr.1 * m + PolynomialData.ofCoefficients qr.2 := by
      apply PolynomialData.polynomial_injective
      rw [PolynomialData.polynomial_plus, PolynomialData.polynomial_times,
        PolynomialData.polynomial_ofCoefficients, PolynomialData.polynomial_ofCoefficients]
      exact (DensePolynomial.divmod_spec c.coefficients m.coefficients).1
    simpa only [map_add,map_mul,hm,mul_zero,zero_add] using (congrArg ev eq).symm

omit [DecidableEq F] in
private theorem residue_sound {k : ℕ} (ev : Multi K k →+* F) (m c : Multi K k)
    (hm : ev m = 0) : ev (residue m c) = ev c := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | succ => rfl
    | zero => exact uniResidue_sound (K := K) ev m c hm

noncomputable abbrev spec (f : Poly K n) := f.polynomial.map φ

omit [DecidableEq F] in
private theorem reduced_spec (m : Multi K n) (hm : φ m = 0) (p : Poly K n) :
    spec φ (reduced m p) = spec φ p := by
  unfold reduced
  split
  · rfl
  · unfold spec
    rw [PolynomialData.polynomial_ofCoefficients]
    unfold PolynomialData.polynomial
    induction p.coefficients with
    | nil => rfl
    | cons c cs ih => simp [DensePolynomial.polynomial,ih,residue_sound φ m c hm]

include sound in
theorem gcdProgram_spec (fuel : ℕ) (m : Multi K n) (hm : φ m = 0) (f g : Poly K n) :
    CommonDivisors (spec φ f) (spec φ g) (spec φ ((gcdProgram fuel m f g).run φ)) := by
  let := Multi.nontrivial (K := K) n
  induction fuel generalizing m f g with
  | zero =>
    rw [gcdProgram,run_pruneGCD _ _ sound]
    have h := Quartic.gcdDecision_spec φ f.polynomial g.polynomial f.natDegree g.natDegree
      (PolynomialData.natDegree_correct f).ge (PolynomialData.natDegree_correct g).ge
    rwa [← gcdDecision_polynomial,QuarticDecision.run_map] at h
  | succ fuel ih =>
    rw [gcdProgram]
    split
    · rename_i hg
      subst g
      simp [spec, Decision.run, CommonDivisors]
    · dsimp only
      rw [run_guard _ _ sound]
      split
      · rename_i hz
        let cut := branchTest m (g.coefficient g.natDegree)
        have hc := (branchTest_spec φ m _ hm).mp hz
        have h := ih cut hz (reduced cut f) (reduced cut (ProjectionData.dropTerm g g.natDegree))
        rw [reduced_spec _ _ hz, reduced_spec _ _ hz] at h
        have ed : spec φ (ProjectionData.dropTerm g g.natDegree) = spec φ g := by
          simp only [spec, ProjectionData.dropTerm,PolynomialData.polynomial_subtract,
            term_polynomial,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,hc,C_0,zero_mul,sub_zero]
        rwa [ed] at h
      · rename_i hn
        have hc := mt (branchTest_spec φ m _ hm).mpr hn
        split
        · rename_i hd
          have e := eq_C_of_natDegree_eq_zero ((PolynomialData.natDegree_correct g).symm.trans hd)
          have hu : IsUnit (spec φ g) := by
            change IsUnit (g.polynomial.map φ)
            rw [congrArg (Polynomial.map φ) e]
            rw [Polynomial.map_C,isUnit_C,isUnit_iff_ne_zero]
            rw [hd] at hc
            exact (PolynomialData.coefficient_correct g 0) ▸ hc
          simp only [Decision.run,spec, PolynomialData.polynomial_one, Polynomial.map_one,CommonDivisors]
          exact fun a => ⟨fun ha => ⟨ha.trans (one_dvd _),ha.trans (one_dvd _)⟩,fun h => h.2.trans hu.dvd⟩
        · rename_i hd
          let r := reduced m (ProjectionData.pseudoRemainder g.natDegree g (f.natDegree+1-g.natDegree) f)
          have step (a : Polynomial F) : (a ∣ spec φ g ∧ a ∣ spec φ r) ↔
              (a ∣ spec φ f ∧ a ∣ spec φ g) := by
            dsimp only [r]
            rw [reduced_spec _ _ hm]
            simp only [spec,pseudoRemainder_polynomial]
            exact pseudoRemainder_common φ f.polynomial g.polynomial g.natDegree _ (by omega)
              (by rw [← PolynomialData.natDegree_correct]; omega)
              (PolynomialData.natDegree_correct g).ge (by simpa using hc) a
          change CommonDivisors _ _ (spec φ ((match removeContent r with
            | none => gcdProgram fuel m g r
            | some v => guard known (branchTest m v.val.1) (fun _ => .leaf g) (fun _ => gcdProgram fuel m g v.val.2)).run φ))
          cases hr : removeContent r with
          | none => exact fun a => (ih m hm g r a).trans (step a)
          | some v =>
            let c := v.val.1
            let h := v.val.2
            have eq : spec φ r = C (φ c) * spec φ h := by
              rw [← v.property]
              simp [spec,c,h]
            rw [run_guard _ _ sound]
            split
            · rename_i hz
              have h0 : spec φ r = 0 := by rw [eq,show φ c = 0 from (branchTest_spec φ m c hm).mp hz]; simp
              intro a
              simpa [h0, Decision.run] using step a
            · rename_i hn
              have unit : IsUnit (C (φ c)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mt (branchTest_spec φ m c hm).mpr hn))
              intro a
              rw [ih m hm g h a, ← step a, eq, unit.dvd_mul_left]

omit [DecidableEq F] in
private theorem degreeModulus_zero (f : Poly K n) (d : ℕ) (hd : (spec φ f).natDegree = d) :
    φ (degreeModulus f d) = 0 := by
  have fold (is : List ℕ) (m : Multi K n) (hm : φ m = 0) :
      φ (is.foldl (fun a i => branchTest a (f.coefficient (d+1+i))) m) = 0 := by
    induction is generalizing m with
    | nil => exact hm
    | cons i is ih =>
      apply ih
      apply (branchTest_spec φ m _ hm).mpr
      rw [PolynomialData.coefficient_correct,← coeff_map]
      exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  exact fold _ 0 (map_zero _)

include sound in
theorem squarefree_spec [CharZero F] (f : Poly K n) :
    Fiber.Spec φ (spec φ f) (((squarefree f).run φ).interpret) := by
  let := Multi.nontrivial (K := K) n
  have deg (p : Poly K n) := Quartic.degreeDecision_spec φ p.polynomial p.natDegree
    (PolynomialData.natDegree_correct p).ge
  have degree_eq (p : Poly K n) :
      (Quartic.degreeDecision p.natDegree p.polynomial).run φ =
        interpretDegree ((pruneDegree known p.natDegree p).run φ) := by
    rw [← degreeDecision_polynomial,QuarticDecision.run_map,run_pruneDegree _ _ sound]
  have hf := deg f
  rw [degree_eq] at hf
  rw [squarefree,Decision.run_bind]
  cases hd : (pruneDegree known f.natDegree f).run φ with
  | none => simpa only [hd,interpretDegree,Option.map_none,Decision.run,FiberData.interpret,Fiber.Spec,spec] using hf
  | some v =>
    obtain ⟨g,d⟩ := v
    simp only [hd,interpretDegree,Option.map_some] at hf
    obtain ⟨eq,hg,hl,he⟩ := hf
    have hn : spec φ g ≠ 0 := by
      intro hz
      apply hl
      rw [← coeff_map,show g.polynomial.map φ = 0 from hz,coeff_zero]
    rw [show spec φ f = spec φ g from eq.symm]
    cases d with
    | zero =>
      change ∀ t, ¬(spec φ g).IsRoot t
      intro t ht
      unfold spec at ht
      rw [eq_C_of_natDegree_eq_zero he,IsRoot.def,eval_C] at ht
      exact hl (by simpa only [coeff_map] using ht)
    | succ d =>
      let m := degreeModulus f (d+1)
      have hm : φ m = 0 := degreeModulus_zero φ f (d+1) (by unfold spec; rw [← eq]; exact he)
      rw [run_guard _ _ sound,ite_eq_left hm,Decision.run_bind,Decision.run_bind]
      let h := (gcdProgram (d+2) m (reduced m g) (reduced m g.derivative)).run φ
      have hh : CommonDivisors (spec φ g) (spec φ g).derivative (spec φ h) := by
        have H := gcdProgram_spec φ sound (d+2) m hm (reduced m g) (reduced m g.derivative)
        rw [reduced_spec φ _ hm,reduced_spec φ _ hm] at H
        simpa only [spec,h,PolynomialData.derivative_correct,derivative_map] using H
      have H := squarefreeFromGCD_spec φ g.polynomial h.polynomial d hg he hn hh
      rw [← PolynomialData.natDegree_correct,degree_eq] at H
      change Fiber.Spec φ (spec φ g)
        (((squarefreeLeaf g d ((pruneDegree known h.natDegree h).run φ)).run φ).interpret)
      cases ha : (pruneDegree known h.natDegree h).run φ with
      | none => simpa only [ha,interpretDegree,Option.map_none,Decision.run,squarefreeLeaf,FiberData.interpret,spec] using H
      | some v =>
        obtain ⟨a,e⟩ := v
        cases e with
        | zero => simpa only [ha,interpretDegree,Option.map_some,Decision.run,squarefreeLeaf,FiberData.interpret,spec] using H
        | succ e =>
          have eqr := congrArg Prod.fst (pseudoDiv_polynomial (e+1) (d+2-(e+1)) g a)
          simp only [Prod.map_fst] at eqr
          simp only [ha,interpretDegree,Option.map_some,Decision.run] at H
          change Fiber.Spec φ (spec φ g) (.roots _ _)
          rw [eqr]
          exact H

end Correct
end CertifiedTopology.PrimitiveProjection
