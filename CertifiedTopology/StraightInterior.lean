module

public import CertifiedTopology.ClosedDescriptions

@[expose] public section

namespace CertifiedTopology.CADDecision

open Set ExecutableIsolation CylindricalData ComputableCAD CADStacks

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K} {n m : ℕ}

/-- Closing a moving slice replaces each finite, strict bound by a weak bound. -/
private theorem closed_mapSlice (f : Fin m → ℝ) (s : Slice (Fin m)) (z : ℝ) :
    z ∈ closedInterval (mapSlice f s) ↔
      (∀ i ∈ low s, f i ≤ z) ∧ (∀ i ∈ high s, z ≤ f i) := by
  cases s <;> simp [closedInterval, mapSlice, low, high]

/-- Over a point of the original base the ambient closure of a lift row is
exactly its closed vertical slice. Continuity of the stack sections rules
out extra heights approaching from neighboring base points. -/
theorem closure_over_base (b : Code K n) (q : Poly K n) (row : ℕ)
    (regular : RegularCode model (.lift b q row))
    (layers : ContinuousLayers model (.lift b q row))
    (x : Fin (n+1) → ℝ) (hb : dropLast x ∈ b.carrier model) :
    x ∈ closure ((Code.lift b q row).carrier model) ↔
      last x ∈ closedInterval ((realStack (specialized model q (dropLast x))).getD row
        (.sector none none)) := by
  let A := (Code.lift b q row).carrier model
  let p := specialized model q (dropLast x)
  let slice := (realStack p).getD row (.sector none none)
  have bound : row < (realStack p).length := (regular.2 _ hb).2
  have inStack : slice ∈ realStack p := by
    rw [show slice = (realStack p)[row] from List.getD_eq_getElem _ _ (regular.2 _ hb).2]
    exact List.getElem_mem _
  have hit := slice_sample (n := 0) () (sortedRoots_order p) none (by simp [Lower]) inStack
  let vert (z : ℝ) : Fin (n+1) → ℝ := Fin.snoc (dropLast x) z
  have fiber : vert ⁻¹' A = {z | Univariate.contains slice z} := by
    ext z
    exact (Code.carrier_lift_snoc model b q row _ z).trans (and_iff_right hb)
  rw [← closedInterval_eq slice ⟨_, hit⟩, ← fiber]
  constructor
  · intro hx
    obtain ⟨m,s,c,he,_,cont⟩ := layers.2
    let T := dropLast ⁻¹' b.carrier model
    let down (w : T) : b.carrier model := ⟨dropLast w.val, w.property⟩
    have cd : Continuous down := (continuous_pi (fun i : Fin n =>
      (continuous_apply i.castSucc).comp (continuous_subtype_val (p := (· ∈ T))))).subtype_mk _
    let H : Set T := {w | last w.val ∈ closedInterval (mapSlice (fun i => c i (down w)) s)}
    have closed : IsClosed H := by
      let height (w : T) := last w.val
      have ch : Continuous height := (continuous_apply _).comp continuous_subtype_val
      have eq : H = (⋂ (i : Fin m) (_ : i ∈ low s), {w | c i (down w) ≤ height w}) ∩
          (⋂ (i : Fin m) (_ : i ∈ high s), {w | height w ≤ c i (down w)}) := by
        ext w
        simpa only [H, height, mem_inter_iff, mem_iInter, mem_ofPred_eq] using
          closed_mapSlice (fun i => c i (down w)) s (last w.val)
      rw [eq]
      exact (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le ((cont i).comp cd) ch).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le ch ((cont i).comp cd))
    have baseImage : Subtype.val '' ((Subtype.val : T → _) ⁻¹' A) = A :=
      image_preimage_eq_of_subset (by
        intro y hy
        exact ⟨⟨y,hy.1⟩,rfl⟩)
    have hx' : (⟨x,hb⟩ : T) ∈ closure ((Subtype.val : T → _) ⁻¹' A) :=
      closure_subtype.mpr (baseImage.symm ▸ hx)
    have included : (Subtype.val : T → _) ⁻¹' A ⊆ H := by
      intro w hw
      obtain ⟨_,hs⟩ := he ▸ (show w.val ∈ (Code.lift b q row).carrier model from hw)
      change last w.val ∈ closedInterval (mapSlice (fun i => c i (down w)) s)
      rw [← closedInterval_eq _ ⟨_,hs⟩]
      exact subset_closure hs
    have atX := closure_minimal included closed hx'
    let shape := mapSlice (fun i => c i ⟨dropLast x,hb⟩) s
    have semantic : vert ⁻¹' A = {z | Univariate.contains shape z} := by
      ext z
      change Fin.snoc (dropLast x) z ∈ (Code.lift b q row).carrier model ↔ _
      rw [he,region_snoc]
      exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hb,h⟩⟩
    have witness : (Slice.sample (n := 0) () slice) ∈ vert ⁻¹' A := fiber.symm ▸ hit
    rw [semantic,closedInterval_eq _ ⟨_,semantic ▸ witness⟩]
    exact atX
  · intro hz
    have cv : Continuous vert := continuous_snoc continuous_const continuous_id
    simpa only [mem_preimage, vert, snoc_dropLast] using cv.closure_preimage_subset A hz

end CertifiedTopology.CADDecision
