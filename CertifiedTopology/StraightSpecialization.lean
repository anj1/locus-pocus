module

public import CertifiedTopology.CADRootCount
public import CertifiedTopology.GermSign

@[expose] public section

namespace CertifiedTopology.StraightSpecialization
open ExecutableIsolation Filter Polynomial
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Coefficients in the germ parameter, each a polynomial in height. -/
abbrev Source (K : Type) [Field K] [LinearOrder K] := List (PolynomialData K)

/-- Strip the common parameter power before specializing at the endpoint. -/
def normalize {R : Type} [Zero R] [DecidableEq R] : List R → ℕ × List R
  | [] => (0,[])
  | a :: p => if a = 0 then let q := normalize p; (q.1+1,q.2) else (0,a::p)

theorem factor_eval {R S : Type} [CommRing R] [DecidableEq R] [CommRing S]
    (f : R →+* S) (p : List R) (t : S) :
    DensePolynomial.eval₂ f t p = t^(normalize p).1 * DensePolynomial.eval₂ f t (normalize p).2 := by
  induction p with
  | nil => simp only [normalize,DensePolynomial.eval₂,pow_zero,one_mul,mul_zero]
  | cons a p ih =>
    by_cases h : a = 0
    · subst a
      simp only [normalize, ↓reduceIte, DensePolynomial.eval₂, map_zero, zero_add]
      rw [ih, pow_succ]
      ring
    · simp only [normalize,h, ↓reduceIte,pow_zero,one_mul]

theorem head_nonzero {R : Type} [Zero R] [DecidableEq R] (p : List R)
    (nonempty : (normalize p).2 ≠ []) : ((normalize p).2.head?.getD 0) ≠ 0 := by
  induction p with
  | nil => exact (nonempty rfl).elim
  | cons a p ih =>
    by_cases h : a = 0
    · simpa [normalize,h] using ih (by simpa [normalize,h] using nonempty)
    · simpa [normalize,h] using h

noncomputable def eval (model : RealModel K) (p : Source K) (t z : ℝ) : ℝ :=
  DensePolynomial.eval₂ (PolynomialData.evalHom model.hom z) t p

/-- Reorient a lifted height polynomial so the common power stripped by
normalization is a power of the base parameter, not of the height. -/
def fromHeight (p : Multi K 2) : Source K :=
  (Multi.substitute (n := 2) (m := 2) p ![Multi.coordinate 1,Multi.coordinate 0]).coefficients

private theorem snoc_two (a b : ℝ) :
    Fin.snoc (![a] : Fin 1 → ℝ) b = (![a,b] : Fin 2 → ℝ) := by
  ext i
  fin_cases i <;> simp [Fin.snoc]

theorem eval_fromHeight (model : RealModel K) (p : Multi K 2) (t z : ℝ) :
    eval model (fromHeight p) t z = (ComputableCAD.specialized (n := 1) model (show ComputableCAD.Poly K 1 from p) ![t]).eval z := by
  have left (q : Multi K 2) : Multi.evalHom model.hom (![z,t] : Fin 2 → ℝ) q =
      eval model q.coefficients t z := by
    rw [← snoc_two z t,Multi.evalHom_snoc]
    rfl
  have right : Multi.evalHom model.hom (![t,z] : Fin 2 → ℝ) p =
      (ComputableCAD.specialized (n := 1) model (show ComputableCAD.Poly K 1 from p) ![t]).eval z := by
    rw [← snoc_two t z,Multi.evalHom_snoc]
    exact PolynomialData.evalHom_correct (Multi.evalHom model.hom (![t] : Fin 1 → ℝ)) z
      (show PolynomialData (Multi K 1) from p)
  unfold fromHeight
  rw [← left,Multi.substitute_correct]
  have swap : (fun i : Fin 2 => Multi.evalHom model.hom (![z,t] : Fin 2 → ℝ)
      (![Multi.coordinate 1,Multi.coordinate 0] i)) = (![t,z] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [Multi.eval_coordinate]
  rw [swap,right]

def candidate (p : Source K) : PolynomialData K := (normalize p).2.head?.getD 0

/-- This implication is the candidate-completeness step for straight germs:
normalizing a nullified endpoint polynomial cannot lose a finite root limit. -/
theorem finite_limit_candidate (model : RealModel K) (p : Source K)
    {A : Type} {l : Filter A} [NeBot l] (t z : A → ℝ) (h : ℝ)
    (ht : Tendsto t l (𝓝 0)) (hz : Tendsto z l (𝓝 h))
    (positive : ∀ᶠ a in l, t a ≠ 0) (roots : ∀ᶠ a in l, eval model p (t a) (z a) = 0) :
    PolynomialData.evalHom model.hom h (candidate p) = 0 := by
  have normalized : ∀ᶠ a in l, eval model (normalize p).2 (t a) (z a) = 0 := by
    filter_upwards [positive,roots] with a ha hr
    unfold eval at hr ⊢
    rw [factor_eval] at hr
    exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ ha)
  have continuous (ps : Source K) : Continuous fun v : ℝ × ℝ => eval model ps v.1 v.2 := by
    induction ps with
    | nil => exact continuous_const
    | cons a ps ih =>
      change Continuous fun v : ℝ × ℝ =>
        PolynomialData.evalHom model.hom v.2 a + v.1 * eval model ps v.1 v.2
      have coeff : Continuous fun v : ℝ × ℝ => PolynomialData.evalHom model.hom v.2 a := by
        simp only [PolynomialData.evalHom_correct]
        exact ((a.polynomial.map model.hom).continuous).comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
      exact coeff.add (continuous_fst.mul ih)
  have limit' : Tendsto (fun a => eval model (normalize p).2 (t a) (z a)) l
      (𝓝 (eval model (normalize p).2 0 h)) :=
    (continuous (normalize p).2).continuousAt.tendsto.comp (ht.prodMk_nhds hz)
  have zeroLimit : Tendsto (fun a => eval model (normalize p).2 (t a) (z a)) l (𝓝 0) :=
    (tendsto_congr' normalized).mpr tendsto_const_nhds
  have zero := tendsto_nhds_unique limit' zeroLimit
  have atZero (ps : Source K) : eval model ps 0 h = PolynomialData.evalHom model.hom h (ps.head?.getD 0) := by
    cases ps <;> simp only [eval,DensePolynomial.eval₂,List.head?_nil,List.head?_cons,
      Option.getD_none,Option.getD_some,mul_zero,zero_mul,add_zero,map_zero]
  simpa only [atZero, candidate] using zero
/-- A root kept between isolating fences converges to their unique endpoint
candidate. The only root information assumed here is the source equation;
candidate completeness is proved by normalization and continuity. -/
theorem bounded_root_limit (model : RealModel K) (p : Source K)
    {A : Type} {l : Filter A} [NeBot l] (t z : A → ℝ) (h lo hi : ℝ)
    (ht : Tendsto t l (𝓝 0)) (positive : ∀ᶠ a in l, t a ≠ 0)
    (roots : ∀ᶠ a in l, eval model p (t a) (z a) = 0)
    (bounded : ∀ᶠ a in l, z a ∈ Set.Icc lo hi)
    (unique : ∀ x ∈ Set.Icc lo hi, PolynomialData.evalHom model.hom x (candidate p) = 0 → x = h) :
    Tendsto z l (𝓝 h) := by
  apply (isCompact_Icc : IsCompact (Set.Icc lo hi)).tendsto_nhds_of_unique_mapClusterPt bounded
  intro x hx cluster
  let finer := l ⊓ Filter.comap z (𝓝 x)
  haveI : NeBot finer := by
    apply (Filter.neBot_inf_comap_iff_map).mpr
    simpa only [inf_comm] using cluster.clusterPt.neBot
  have parameter : Tendsto t finer (𝓝 0) := ht.mono_left inf_le_left
  have height : Tendsto z finer (𝓝 x) := Filter.tendsto_iff_comap.mpr inf_le_right
  exact unique x hx (finite_limit_candidate model p t z x parameter height
    (positive.filter_mono inf_le_left) (roots.filter_mono inf_le_left))

/-- Every bounded cluster height is a root of the normalized endpoint
polynomial, even when the branch is not known to converge beforehand. -/
theorem cluster_candidate (model : RealModel K) (p : Source K)
    {A : Type} {l : Filter A} (t z : A → ℝ) (h : ℝ)
    (ht : Tendsto t l (𝓝 0)) (positive : ∀ᶠ a in l, t a ≠ 0)
    (roots : ∀ᶠ a in l, eval model p (t a) (z a) = 0) (cluster : MapClusterPt h l z) :
    PolynomialData.evalHom model.hom h (candidate p) = 0 := by
  let finer := l ⊓ Filter.comap z (𝓝 h)
  haveI : NeBot finer := by
    apply (Filter.neBot_inf_comap_iff_map).mpr
    simpa only [inf_comm] using cluster.clusterPt.neBot
  exact finite_limit_candidate model p t z h (ht.mono_left inf_le_left)
    (Filter.tendsto_iff_comap.mpr inf_le_right)
    (positive.filter_mono inf_le_left) (roots.filter_mono inf_le_left)

/-- Ranks above the final fence escape to positive infinity: a finite
cluster there would contradict completeness of the endpoint candidates. -/
theorem escape_above (model : RealModel K) (p : Source K)
    {A : Type} {l : Filter A} (t z : A → ℝ) (fence : ℝ)
    (ht : Tendsto t l (𝓝 0)) (positive : ∀ᶠ a in l, t a ≠ 0)
    (roots : ∀ᶠ a in l, eval model p (t a) (z a) = 0)
    (above : ∀ᶠ a in l, fence ≤ z a)
    (no_candidate : ∀ h, fence ≤ h → PolynomialData.evalHom model.hom h (candidate p) ≠ 0) :
    Tendsto z l atTop := by
  apply Filter.tendsto_atTop.mpr
  intro height
  by_contra failed
  have frequentlyBelow : ∃ᶠ a in l, z a < height := by
    simpa only [not_le] using (Filter.not_eventually.mp failed)
  have compactlyOften : ∃ᶠ a in l, z a ∈ Set.Icc fence height :=
    (frequentlyBelow.and_eventually above).mono (fun _ h => ⟨h.2,h.1.le⟩)
  obtain ⟨h,hf,cluster⟩ := (isCompact_Icc : IsCompact (Set.Icc fence height)).exists_mapClusterPt_of_frequently compactlyOften
  exact no_candidate h hf.1 (cluster_candidate model p t z h ht positive roots cluster)

/-- The symmetric exterior rank group escapes to negative infinity. -/
theorem escape_below (model : RealModel K) (p : Source K)
    {A : Type} {l : Filter A} (t z : A → ℝ) (fence : ℝ)
    (ht : Tendsto t l (𝓝 0)) (positive : ∀ᶠ a in l, t a ≠ 0)
    (roots : ∀ᶠ a in l, eval model p (t a) (z a) = 0)
    (below : ∀ᶠ a in l, z a ≤ fence)
    (no_candidate : ∀ h, h ≤ fence → PolynomialData.evalHom model.hom h (candidate p) ≠ 0) :
    Tendsto z l atBot := by
  apply Filter.tendsto_atBot.mpr
  intro height
  by_contra failed
  have frequentlyAbove : ∃ᶠ a in l, height < z a := by
    simpa only [not_le] using (Filter.not_eventually.mp failed)
  have compactlyOften : ∃ᶠ a in l, z a ∈ Set.Icc height fence :=
    (frequentlyAbove.and_eventually below).mono (fun _ h => ⟨h.1.le,h.2⟩)
  obtain ⟨h,hf,cluster⟩ := (isCompact_Icc : IsCompact (Set.Icc height fence)).exists_mapClusterPt_of_frequently compactlyOften
  exact no_candidate h hf.2 (cluster_candidate model p t z h ht positive roots cluster)

/-- Ordinary roots of the nonzero normalized endpoint polynomial. -/
def candidates (model : RealModel K) (p : Source K) : List (AlgebraicRoot.Root model) :=
  AlgebraicRoot.roots model (isolate model (candidate p).coefficients)

theorem candidates_complete (model : RealModel K) (p : Source K)
    (nonempty : (normalize p).2 ≠ [])
    {A : Type} {l : Filter A} [NeBot l] (t z : A → ℝ) (h : ℝ)
    (ht : Tendsto t l (𝓝 0)) (hz : Tendsto z l (𝓝 h))
    (positive : ∀ᶠ a in l, t a ≠ 0) (roots : ∀ᶠ a in l, eval model p (t a) (z a) = 0) :
    ∃ r ∈ candidates model p, r.value = h := by
  have root := finite_limit_candidate model p t z h ht hz positive roots
  have hn : candidate p ≠ 0 := head_nonzero p nonempty
  have np : realPoly model.hom (candidate p).coefficients ≠ 0 := by
    rw [ne_eq, realPoly, Polynomial.map_eq_zero_iff model.hom.injective]
    intro hzero
    apply hn
    apply PolynomialData.polynomial_injective
    change (candidate p).polynomial = (0 : PolynomialData K).polynomial
    rw [PolynomialData.polynomial_zero]
    exact hzero
  apply AlgebraicRoot.roots_complete model (isolate model (candidate p).coefficients) np
  change (realPoly model.hom (candidate p).coefficients).eval h = 0
  simpa only [PolynomialData.evalHom_correct, PolynomialData.polynomial] using root

/-- Check the emitted endpoint windows against complete exact isolation.
This deliberately includes candidates with no incoming real roots. -/
def checkCandidateWindows (model : RealModel K) (p : Source K) (claimed : List Window) : Bool :=
  claimed == (candidates model p).map AlgebraicRoot.Root.window

theorem checked_candidates_complete (model : RealModel K) (p : Source K)
    (claimed : List Window) (checked : checkCandidateWindows model p claimed = true)
    (nonempty : (normalize p).2 ≠ [])
    {A : Type} {l : Filter A} [NeBot l] (t z : A → ℝ) (h : ℝ)
    (ht : Tendsto t l (𝓝 0)) (hz : Tendsto z l (𝓝 h))
    (positive : ∀ᶠ a in l, t a ≠ 0) (roots : ∀ᶠ a in l, eval model p (t a) (z a) = 0) :
    ∃ r ∈ candidates model p, r.window ∈ claimed ∧ r.value = h := by
  have eq := beq_iff_eq.mp checked
  obtain ⟨r,hr,value⟩ := candidates_complete model p nonempty t z h ht hz positive roots
  exact ⟨r,hr,eq.symm ▸ List.mem_map_of_mem hr,value⟩

end CertifiedTopology.StraightSpecialization
