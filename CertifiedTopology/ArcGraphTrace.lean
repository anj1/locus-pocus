module

public import CertifiedTopology.StackTraceGeometry

@[expose] public section

namespace CertifiedTopology.ArcGraphTrace
open Set Filter
open scoped Topology

/-- Closing a graph arc commutes with forgetting its dependent base
coordinate, provided the chosen branch has the certified endpoint limit.
No smoothness or nonzero derivative at the endpoint is required. -/
theorem closure_iff (C : Set (Fin 3 → ℝ)) (curve : ℝ → ℝ) (endpoint height : ℝ)
    (positive : ∀ x ∈ C, 0 < x 0)
    (graph : ∀ x ∈ C, x 1 = curve (x 0))
    (limit : Tendsto curve (𝓝[>] (0 : ℝ)) (𝓝 endpoint)) :
    ![0,endpoint,height] ∈ closure C ↔
      (0,height) ∈ closure ((fun x : Fin 3 → ℝ => (x 0,x 2)) '' C) := by
  let projection (x : Fin 3 → ℝ) := (x 0,x 2)
  have continuous : Continuous projection := (continuous_apply 0).prodMk (continuous_apply 2)
  constructor
  · intro hit
    exact mem_closure_image continuous.continuousAt hit
  · intro hit
    obtain ⟨F,nontrivial,parameter,vertical,members⟩ := StackTraceGeometry.approach hit (by
      rintro _ ⟨x,hx,rfl⟩
      exact positive x hx)
    letI := nontrivial
    let lift (v : ℝ × ℝ) : Fin 3 → ℝ := ![v.1,curve v.1,v.2]
    have tends : Tendsto lift F (𝓝 ![0,endpoint,height]) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact parameter.mono_right nhdsWithin_le_nhds
      · exact limit.comp parameter
      · exact vertical
    apply mem_closure_of_tendsto tends
    filter_upwards [members] with v hv
    obtain ⟨x,hx,eq⟩ := hv
    have same : lift v = x := by
      rw [← eq]
      ext i
      fin_cases i <;> simp [lift,graph x hx]
    exact same.symm ▸ hx

theorem closure_at (C : Set (Fin 3 → ℝ)) (curve parameter : ℝ → ℝ)
    (center endpoint height : ℝ) (continuousParameter : Continuous parameter)
    (zero : parameter center = 0)
    (positive : ∀ x ∈ C, 0 < parameter (x 0))
    (graph : ∀ x ∈ C, x 1 = curve (parameter (x 0)))
    (limit : Tendsto curve (𝓝[>] (0 : ℝ)) (𝓝 endpoint)) :
    ![center,endpoint,height] ∈ closure C ↔
      (center,height) ∈ closure ((fun x : Fin 3 → ℝ => (x 0,x 2)) '' C) := by
  let projection (x : Fin 3 → ℝ) := (x 0,x 2)
  have continuous : Continuous projection := (continuous_apply 0).prodMk (continuous_apply 2)
  constructor
  · exact fun hit => mem_closure_image continuous.continuousAt hit
  · intro hit
    let D := projection '' C
    let F := 𝓝[D] (center,height)
    have nontrivial : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hit
    letI := nontrivial
    have members : ∀ᶠ v in F, v ∈ D := self_mem_nhdsWithin
    have first : Tendsto Prod.fst F (𝓝 center) :=
      (continuous_fst.tendsto (center,height)).mono_left nhdsWithin_le_nhds
    have vertical : Tendsto Prod.snd F (𝓝 height) :=
      (continuous_snd.tendsto (center,height)).mono_left nhdsWithin_le_nhds
    have distance : Tendsto (fun v : ℝ × ℝ => parameter v.1) F (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa only [zero,Function.comp_def] using (continuousParameter.tendsto center).comp first
      · filter_upwards [members] with v hv
        obtain ⟨x,hx,rfl⟩ := hv
        exact positive x hx
    let lift (v : ℝ × ℝ) : Fin 3 → ℝ := ![v.1,curve (parameter v.1),v.2]
    have tends : Tendsto lift F (𝓝 ![center,endpoint,height]) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact first
      · exact limit.comp distance
      · exact vertical
    apply mem_closure_of_tendsto tends
    filter_upwards [members] with v hv
    obtain ⟨x,hx,eq⟩ := hv
    have same : lift v = x := by
      rw [← eq]
      ext i
      fin_cases i <;> simp [lift,projection,graph x hx]
    exact same.symm ▸ hx

/-- Infinite base-coordinate limits rule out finite ambient boundary
points; finite limits identify the only possible endpoint fiber. -/
theorem endpoint_condition (C : Set (Fin 3 → ℝ)) (curve parameter : ℝ → ℝ)
    (center : ℝ) (continuousParameter : Continuous parameter) (zero : parameter center = 0)
    (positive : ∀ x ∈ C, 0 < parameter (x 0))
    (graph : ∀ x ∈ C, x 1 = curve (parameter (x 0)))
    (limitEnd : StackTraceGeometry.End) (limit : limitEnd.converges curve)
    (point : Fin 3 → ℝ) (first : point 0 = center) (hit : point ∈ closure C) :
    limitEnd.below (point 1) ∧ limitEnd.above (point 1) := by
  let F := 𝓝[C] point
  have nontrivial : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hit
  letI := nontrivial
  have members : ∀ᶠ x in F, x ∈ C := self_mem_nhdsWithin
  have hp : Tendsto (fun x : Fin 3 → ℝ => parameter (x 0)) F (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,members.mono fun x hx => positive x hx⟩
    have cont : Continuous (fun x : Fin 3 → ℝ => parameter (x 0)) :=
      continuousParameter.comp (continuous_apply 0)
    simpa only [Function.comp_apply,first,zero] using (cont.tendsto point).mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun x : Fin 3 → ℝ => x 1) F (𝓝 (point 1)) :=
    ((continuous_apply 1).tendsto point).mono_left nhdsWithin_le_nhds
  exact ⟨StackTraceGeometry.End.lower_bound curve _ _ limitEnd (point 1) limit hp hv
      (members.mono fun x hx => (graph x hx).symm.le),
    StackTraceGeometry.End.upper_bound curve _ _ limitEnd (point 1) limit hp hv
      (members.mono fun x hx => (graph x hx).le)⟩

end CertifiedTopology.ArcGraphTrace
