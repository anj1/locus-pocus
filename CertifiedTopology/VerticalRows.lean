module

public import CertifiedTopology.VerticalGerm
public import CertifiedTopology.CADArcRows

@[expose] public section

namespace CertifiedTopology.VerticalRows
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADStacks
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

theorem closure_fixed (C : Set (Fin 3 → ℝ)) (a y z : ℝ)
    (fixed : ∀ x ∈ C, x 0 = a) :
    ![a,y,z] ∈ closure C ↔ (y,z) ∈ closure ((fun x : Fin 3 → ℝ => (x 1,x 2)) '' C) := by
  let projection (x : Fin 3 → ℝ) := (x 1,x 2)
  let lift (v : ℝ × ℝ) : Fin 3 → ℝ := ![a,v.1,v.2]
  have cp : Continuous projection := (continuous_apply 1).prodMk (continuous_apply 2)
  have cl : Continuous lift := by unfold lift; fun_prop
  constructor
  · exact fun hit => mem_closure_image cp.continuousAt hit
  · intro hit
    have mapped := mem_closure_image cl.continuousAt hit
    apply closure_mono (s := lift '' (projection '' C)) (t := C) _ mapped
    rintro _ ⟨v,⟨x,hx,eq⟩,rfl⟩
    have same : lift v = x := by
      rw [← eq]
      ext i
      fin_cases i <;> simp [lift,projection,fixed x hx]
    exact same.symm ▸ hx

theorem row_image (b : ComputableCAD.Cell model 2) (q : Poly K 2) {m : ℕ}
    (a : ℝ) (base : Set ℝ)
    (fiber : ∀ x : Fin 2 → ℝ, x ∈ b.carrier ↔ x 0 = a ∧ x 1 ∈ base)
    (roots : Fin m → ℝ → ℝ)
    (stack : ∀ t ∈ base, List.ofFn (fun i => roots i t) = sortedRoots (specialized model q ![a,t]))
    (row : Fin (2*m+1)) :
    (fun x : Fin 3 → ℝ => (x 1,x 2)) '' (Code.lift b.code q row.val).carrier model =
      StackTraceForms.sliceCarrier base roots (StackTraceForms.rowShape row) := by
  have frame (t : ℝ) (ht : t ∈ base) : realStack (specialized model q ![a,t]) =
      (CADStacks.frame m).map (mapSlice (fun i => roots i t)) := by
    rw [CADStacks.frame,slicesOf_map,Option.map_none,← List.ofFn_eq_map,stack t ht,slicesOf_real,realStack]
  have shape (t : ℝ) (ht : t ∈ base) :
      (realStack (specialized model q ![a,t])).getD row.val (.sector none none) =
        mapSlice (fun i => roots i t) (StackTraceForms.rowShape row) := by
    rw [frame t ht]
    have bound : row.val < (CADStacks.frame m).length := by simpa [CADStacks.frame,slicesOf_length] using row.isLt
    rw [List.getD_eq_getElem _ _ (by simpa using bound),List.getElem_map]
    rfl
  ext v
  obtain ⟨t,z⟩ := v
  rw [CADArcRows.slice_mem]
  constructor
  · rintro ⟨x,hx,eq⟩
    have first : x 1 = t := congrArg Prod.fst eq
    have lastEq : x 2 = z := congrArg Prod.snd eq
    have hb := (fiber (dropLast x)).mp hx.1
    have down : dropLast x = ![a,t] := by
      ext i
      fin_cases i
      · exact hb.1
      · exact first
    have ht : t ∈ base := by
      have membership := hb.2
      change x 1 ∈ base at membership
      rw [first] at membership
      exact membership
    refine ⟨ht,?_⟩
    have member := hx.2
    change Univariate.contains ((realStack (specialized model q (dropLast x))).getD row.val (.sector none none)) (x 2) at member
    rw [down,shape t ht,lastEq] at member
    exact member
  · rintro ⟨ht,hz⟩
    refine ⟨![a,t,z],?_,rfl⟩
    change dropLast (![a,t,z] : Fin 3 → ℝ) ∈ b.carrier ∧ _
    have down : dropLast (![a,t,z] : Fin 3 → ℝ) = ![a,t] := by ext i; fin_cases i <;> rfl
    rw [down]
    refine ⟨(fiber _).mpr ⟨rfl,ht⟩,?_⟩
    change Univariate.contains ((realStack (specialized model q ![a,t])).getD row.val (.sector none none)) z
    rw [shape t ht]
    exact hz

theorem row_correct (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps)) (e : ExactPoint model 2) (reverse : Bool)
    (cert : VerticalGerm.Certificate b ps e reverse) (base : Set ℝ)
    (fiber : ∀ x : Fin 2 → ℝ, x ∈ b.carrier ↔ x 0 = e.value 0 ∧ x 1 ∈ base)
    (positive : ∀ t, StraightChart.atParam (e.value 1) reverse t ∈ base → 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), StraightChart.atParam (e.value 1) reverse t ∈ base)
    {m : ℕ} (roots : Fin m → ℝ → ℝ)
    (stack : ∀ t ∈ base, List.ofFn (fun i => roots i t) =
      sortedRoots (specialized model (stackSource b ps) ![e.value 0,t]))
    (row : Fin (2*m+1)) (z : ℝ) :
    (StackTraceForms.rowFormula cert.fences
      (StackTraceForms.tagsFromCounts cert.fences cert.counts m) row).holds e.model ![z] ↔
      ![e.value 0,e.value 1,z] ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model) := by
  let x := StraightChart.atParam (e.value 1) reverse
  have source : ∀ᶠ t in 𝓝[>] (0 : ℝ), List.ofFn (fun i => roots i (x t)) =
      sortedRoots (specialized model (stackSource b ps) (VerticalGerm.path e reverse t)) :=
    germ.mono fun t ht => stack _ ht
  have equations : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      StraightSpecialization.eval e.model (FixedBaseGerm.source e (stackSource b ps) reverse) t (roots i (x t)) = 0 := by
    filter_upwards [germ,source] with t ht hs i
    rw [FixedBaseGerm.eval_source]
    have member : VerticalGerm.path e reverse t ∈ b.carrier := (fiber _).mpr ⟨rfl,ht⟩
    apply (mem_sortedRoots (stackSource_spec b ps inv ⟨_,member⟩).1 _).mp
    rw [← hs]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have localTrace := StackTraceForms.rows_fromCounts_correct cert.fences cert.counts (x ⁻¹' base) positive germ
    (fun i t => roots i (x t)) equations (source.mono fun t ht => ht.symm ▸ sortedRoots_order _) (by
      filter_upwards [source,cert.checked] with t hs hc i
      rw [hs]
      exact hc i) row z
  have translated := StraightChart.trace_at_endpoint (e.value 1) reverse base roots (StackTraceForms.rowShape row) z
  have fixed := closure_fixed ((Code.lift b.code (stackSource b ps) row.val).carrier model) (e.value 0) (e.value 1) z
    (fun p hp => ((fiber (dropLast p)).mp hp.1).1)
  rw [row_image b (stackSource b ps) (e.value 0) base fiber roots stack row] at fixed
  exact (localTrace.trans translated).trans fixed.symm

end CertifiedTopology.VerticalRows
