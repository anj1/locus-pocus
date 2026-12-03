module

public import CertifiedTopology.CADArcRows

@[expose] public section

namespace CertifiedTopology.CADArcEndpoints
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADStacks
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

/-- The dependent coordinate's endpoint is obtained from the original
straight lift, including infinite endpoints. This supplies the branch
limit used by the higher stack's ambient closure theorem. -/
theorem limit (a : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : a.Invariant (ComputableCAD.project ps)) (r : AlgebraicRoot.Root model) (reverse : Bool)
    (cert : StraightAlgebraicChart.Certificate a ps r reverse)
    {m : ℕ} (roots : Fin m → ℝ → ℝ)
    (stack : ∀ x, ![x] ∈ a.carrier → List.ofFn (fun i => roots i x) =
      sortedRoots (specialized model (stackSource a ps) ![x]))
    (i : Fin m) (curve : ℝ → ℝ)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ![StraightChart.atParam r.value reverse t,curve t] ∈
        (Code.lift a.code (stackSource a ps) (2*i.val+1)).carrier model) :
    (StraightStackLimits.assign cert.counts i.val).holds cert.fences curve := by
  let x := StraightChart.atParam r.value reverse
  let rs (t : ℝ) := List.ofFn (fun i => roots i (x t))
  have baseGerm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ![x t] ∈ a.carrier := by
    filter_upwards [germ] with t ht
    have base := ht.1
    have coordinates : (fun i : Fin 1 => (![x t,curve t] : Fin 2 → ℝ) i.castSucc) = ![x t] := by
      ext i; fin_cases i; rfl
    exact coordinates ▸ base
  have sorted : ∀ᶠ t in 𝓝[>] (0 : ℝ), rs t =
      sortedRoots (specialized model (stackSource a ps) ![x t]) := by
    filter_upwards [baseGerm] with t ht
    exact stack _ ht
  have position : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ index : Fin (rs t).length,
      index.val = i.val ∧ (rs t).get index = curve t := by
    filter_upwards [sorted,germ] with t hs ht
    let index : Fin (sortedRoots (specialized model (stackSource a ps) ![x t])).length :=
      ⟨i.val,by rw [← hs]; simpa only [rs,List.length_ofFn] using i.isLt⟩
    have member : Univariate.contains
        ((realStack (specialized model (stackSource a ps) ![x t])).getD (2*i.val+1) (.sector none none)) (curve t) := ht.2
    have point := CADArcGeometry.section_position _ (2*i.val+1) index rfl (curve t) member
    refine ⟨⟨i.val,by simp only [rs,List.length_ofFn]; exact i.isLt⟩,rfl,?_⟩
    simp only [List.get_eq_getElem] at point ⊢
    exact (List.getElem_of_eq hs (by simpa only [rs,List.length_ofFn] using i.isLt)).trans point
  apply StraightStackLimits.assigned_limit cert.fences cert.counts i.val curve _ rs _ position _
  · filter_upwards [position,sorted,baseGerm] with t hp hs ht
    rw [StraightAlgebraicSource.eval_source]
    obtain ⟨index,_,point⟩ := hp
    apply (mem_sortedRoots (stackSource_spec a ps inv ⟨![x t],ht⟩).1 _).mp
    rw [← hs,← point]
    exact List.get_mem _ _
  · exact sorted.mono fun t ht => ht.symm ▸ sortedRoots_order _
  · filter_upwards [sorted,cert.checked] with t ht hc k
    rw [ht]
    exact hc k

end CertifiedTopology.CADArcEndpoints
