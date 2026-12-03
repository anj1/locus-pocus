module

public import CertifiedTopology.StraightEndpoints

@[expose] public section

namespace CertifiedTopology.SliceGerm
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks AlgebraicRoot
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

def test (model : RealModel K) (lo hi : Option (Root model)) (reverse : Bool) : SignFormula K 1 :=
  if reverse then
    (lo.elim (.truth true) fun r => isolatedCut model r .above).and
      (hi.elim (.truth true) fun r => (isolatedCut model r .above).not)
  else
    (lo.elim (.truth true) fun r => (isolatedCut model r .below).not).and
      (hi.elim (.truth true) fun r => isolatedCut model r .below)

theorem test_correct (lo hi : Option (Root model)) (reverse : Bool) (x : ℝ) :
    (test model lo hi reverse).holds model ![x] ↔
      if reverse then (∀ r ∈ lo, r.value < x) ∧ (∀ r ∈ hi, x ≤ r.value)
      else (∀ r ∈ lo, r.value ≤ x) ∧ (∀ r ∈ hi, x < r.value) := by
  cases reverse <;> cases lo <;> cases hi <;>
    simp [test,SignFormula.holds,isolatedCut_correct,side_below,side_above,sub_neg,sub_pos]

/-- A one-sided interval germ may have an algebraic center outside the
current coefficient field; only its certified order relations are needed. -/
theorem germ_of_bounds (lo hi : Option (Root model)) (center : ℝ) (reverse : Bool)
    (bounds : if reverse then (∀ r ∈ lo, r.value < center) ∧ (∀ r ∈ hi, center ≤ r.value)
      else (∀ r ∈ lo, r.value ≤ center) ∧ (∀ r ∈ hi, center < r.value)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Univariate.contains (mapSlice Root.value (.sector lo hi)) (StraightChart.atParam center reverse t) := by
  have limit : Tendsto (StraightChart.atParam (center) reverse) (𝓝 (0 : ℝ)) (𝓝 (center)) := by
    have constant : Tendsto (fun _ : ℝ => center) (𝓝 (0 : ℝ)) (𝓝 (center)) := tendsto_const_nhds
    have identity : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_id
    cases reverse
    · change Tendsto (fun t : ℝ => center+t) _ _
      simpa only [add_zero] using constant.add identity
    · change Tendsto (fun t : ℝ => center-t) _ _
      simpa only [sub_zero] using constant.sub identity
  have lower : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ lo,
      r.value < StraightChart.atParam (center) reverse t := by
    cases reverse
    · filter_upwards [self_mem_nhdsWithin] with t ht r hr
      change 0 < t at ht
      have bound := bounds.1 r hr
      simp only [StraightChart.atParam,Bool.false_eq_true,ite_false]
      linarith
    · cases lo with
      | none => exact Filter.Eventually.of_forall fun _ _ h => by cases h
      | some r =>
        have close := limit.eventually (isOpen_Ioi.mem_nhds (bounds.1 r rfl))
        filter_upwards [close.filter_mono nhdsWithin_le_nhds] with t ht s hs
        obtain rfl := Option.mem_some_iff.mp hs
        exact ht
  have upper : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ hi,
      StraightChart.atParam (center) reverse t < r.value := by
    cases reverse
    · cases hi with
      | none => exact Filter.Eventually.of_forall fun _ _ h => by cases h
      | some r =>
        have close := limit.eventually (isOpen_Iio.mem_nhds (bounds.2 r rfl))
        filter_upwards [close.filter_mono nhdsWithin_le_nhds] with t ht s hs
        obtain rfl := Option.mem_some_iff.mp hs
        exact ht
    · filter_upwards [self_mem_nhdsWithin] with t ht r hr
      change 0 < t at ht
      have bound := bounds.2 r hr
      simp only [StraightChart.atParam,ite_true]
      linarith
  filter_upwards [lower,upper] with t hl hu
  constructor
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := Option.mem_map.mp ha
    exact hl r hr
  · intro a ha
    obtain ⟨r,hr,rfl⟩ := Option.mem_map.mp ha
    exact hu r hr

/-- Exact one-sided interval recognition at an arbitrary coefficient-field
center. This is also used after fixing an algebraic coordinate of a CAD arc. -/
def recognize (model : RealModel K) (s : Slice (Root model)) (center : K) (reverse : Bool) :
    Option (PLift (∀ᶠ t in 𝓝[>] (0 : ℝ),
      Univariate.contains (mapSlice Root.value s) (StraightChart.atParam (model.hom center) reverse t))) := by
  cases s with
  | sectionAt _ => exact none
  | sector lo hi =>
    let sample := (ExactPoint.origin model).extend (.base center)
    if accepted : (test model lo hi reverse).atSample sample = true then
      refine some ⟨?_⟩
      have value : sample.value = ![model.hom center] := by
        rw [ExactPoint.value_extend]
        ext i
        fin_cases i
        rfl
      have bounds := (test_correct lo hi reverse (model.hom center)).mp
        (value ▸ (SignFormula.atSample_correct _ _).mp accepted)
      exact germ_of_bounds lo hi (model.hom center) reverse bounds
    else exact none

end CertifiedTopology.SliceGerm
