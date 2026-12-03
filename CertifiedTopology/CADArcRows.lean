module

public import CertifiedTopology.CADArcCertificate
public import CertifiedTopology.ArcGraphTrace

@[expose] public section

namespace CertifiedTopology.CADArcRows
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADStacks
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

theorem slice_mem {m : ℕ} (base : Set ℝ) (roots : Fin m → ℝ → ℝ)
    (shape : Slice (Fin m)) (x z : ℝ) :
    (x,z) ∈ StackTraceForms.sliceCarrier base roots shape ↔
      x ∈ base ∧ Univariate.contains (mapSlice (fun i => roots i x) shape) z := by
  cases shape <;>
    simp [StackTraceForms.sliceCarrier,StackTraceGeometry.sectionCarrier,StackTraceGeometry.sector,
      mapSlice,Univariate.contains,Slice.Contains,Aff.eval,Option.mem_map]

/-- Forgetting the dependent coordinate maps each original lifted row
onto the corresponding planar ranked slice. No new height roots are lifted. -/
theorem row_image (b : ComputableCAD.Cell model 2) (q : Poly K 2) {m : ℕ}
    (base : Set ℝ) (curve : ℝ → ℝ)
    (graph : ∀ x : Fin 2 → ℝ, x ∈ b.carrier ↔ x 0 ∈ base ∧ x 1 = curve (x 0))
    (roots : Fin m → ℝ → ℝ)
    (stack : ∀ t ∈ base, List.ofFn (fun i => roots i t) =
      sortedRoots (specialized model q ![t,curve t])) (row : Fin (2*m+1)) :
    (fun x : Fin 3 → ℝ => (x 0,x 2)) '' (Code.lift b.code q row.val).carrier model =
      StackTraceForms.sliceCarrier base roots (StackTraceForms.rowShape row) := by
  have frame (t : ℝ) (ht : t ∈ base) : realStack (specialized model q ![t,curve t]) =
      (CADStacks.frame m).map (mapSlice (fun i => roots i t)) := by
    rw [CADStacks.frame,slicesOf_map,Option.map_none,← List.ofFn_eq_map,stack t ht,slicesOf_real,realStack]
  have shape (t : ℝ) (ht : t ∈ base) :
      (realStack (specialized model q ![t,curve t])).getD row.val (.sector none none) =
        mapSlice (fun i => roots i t) (StackTraceForms.rowShape row) := by
    rw [frame t ht]
    have bound : row.val < (CADStacks.frame m).length := by
      simpa [CADStacks.frame,slicesOf_length] using row.isLt
    rw [List.getD_eq_getElem _ _ (by simpa using bound),List.getElem_map]
    rfl
  ext v
  obtain ⟨t,z⟩ := v
  rw [slice_mem]
  constructor
  · rintro ⟨x,hx,eq⟩
    have first : x 0 = t := congrArg Prod.fst eq
    have lastEq : x 2 = z := congrArg Prod.snd eq
    have baseHit := (graph (dropLast x)).mp hx.1
    have down : dropLast x = ![t,curve t] := by
      ext i
      fin_cases i
      · exact first
      · change x 1 = curve t
        have h := baseHit.2
        change x 1 = curve (x 0) at h
        rw [first] at h
        exact h
    have ht : t ∈ base := by
      have h := baseHit.1
      change x 0 ∈ base at h
      rw [first] at h
      exact h
    refine ⟨ht,?_⟩
    have membership := hx.2
    change Univariate.contains ((realStack (specialized model q (dropLast x))).getD row.val (.sector none none)) (x 2) at membership
    rw [down,shape t ht,lastEq] at membership
    exact membership
  · rintro ⟨ht,hz⟩
    refine ⟨![t,curve t,z],?_,rfl⟩
    change dropLast (![t,curve t,z] : Fin 3 → ℝ) ∈ b.carrier ∧ _
    have down : dropLast (![t,curve t,z] : Fin 3 → ℝ) = ![t,curve t] := by ext i; fin_cases i <;> rfl
    rw [down]
    refine ⟨(graph _).mpr ⟨ht,rfl⟩,?_⟩
    change Univariate.contains ((realStack (specialized model q ![t,curve t])).getD row.val (.sector none none)) z
    rw [shape t ht]
    exact hz

/-- Endpoint traces for every section and sector above the selected
algebraic branch. The height limits are derived from the eliminant and
shared counts, while the dependent base coordinate uses its own certified
branch limit. -/
theorem row_correct (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps)) (r : AlgebraicRoot.Root model) (reverse : Bool)
    (cert : CADArcCertificate.Certificate b ps r reverse)
    (a : Code K 1) (q : Poly K 1) (j : ℕ) (code : b.code = .lift a q j) (odd : j % 2 = 1)
    (base : Set ℝ) (curve : ℝ → ℝ)
    (graph : ∀ x : Fin 2 → ℝ, x ∈ b.carrier ↔ x 0 ∈ base ∧ x 1 = curve (x 0))
    (positive : ∀ t, StraightChart.atParam r.value reverse t ∈ base → 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), StraightChart.atParam r.value reverse t ∈ base)
    (endpoint : ℝ) (curveLimit : Tendsto (fun t => curve (StraightChart.atParam r.value reverse t))
      (𝓝[>] (0 : ℝ)) (𝓝 endpoint))
    {m : ℕ} (roots : Fin m → ℝ → ℝ)
    (stack : ∀ t ∈ base, List.ofFn (fun i => roots i t) =
      sortedRoots (specialized model (stackSource b ps) ![t,curve t]))
    (row : Fin (2*m+1)) (z : ℝ) :
    (StackTraceForms.rowFormula cert.fences
      (StackTraceForms.tagsFromCounts cert.fences cert.counts.val m) row).holds
        (AlgebraicField.realModel r) ![z] ↔
      ![r.value,endpoint,z] ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model) := by
  let x := StraightChart.atParam r.value reverse
  let parameter := StraightChart.parameter r.value reverse
  let path (t : ℝ) : Fin 2 → ℝ := ![x t,curve (x t)]
  have pathGerm : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ b.carrier :=
    germ.mono fun t ht => (graph _).mpr ⟨ht,rfl⟩
  have pathStack : ∀ᶠ t in 𝓝[>] (0 : ℝ), List.ofFn (fun i => roots i (x t)) =
      sortedRoots (specialized model (stackSource b ps) (path t)) :=
    germ.mono fun t ht => stack _ ht
  have limits := CADArcCertificate.assigned_limits b ps inv r reverse cert a q j code odd path
    (fun t => by ext i; fin_cases i; rfl) pathGerm (fun i t => roots i (x t)) pathStack
  have localTrace := StackTraceForms.row_correct cert.fences
    (StackTraceForms.tagsFromCounts cert.fences cert.counts.val m) (x ⁻¹' base) positive germ
    (fun i t => roots i (x t)) (by
      intro i
      rw [StackTraceForms.tagsFromCounts_get]
      exact limits i) (by
      filter_upwards [pathStack] with t ht
      exact List.pairwise_ofFn.mp (ht.symm ▸ sortedRoots_order _)) row z
  have translated := StraightChart.trace_at_endpoint r.value reverse base roots (StackTraceForms.rowShape row) z
  have graphTrace := ArcGraphTrace.closure_at
    ((Code.lift b.code (stackSource b ps) row.val).carrier model)
    (fun t => curve (x t)) parameter r.value endpoint z (by
      cases reverse
      · exact continuous_id.sub continuous_const
      · exact continuous_const.sub continuous_id)
    (by cases reverse <;> simp [parameter,StraightChart.parameter]) (by
      intro point hp
      have hb := (graph (dropLast point)).mp hp.1
      apply positive (parameter (point 0))
      have inverse : x (parameter (point 0)) = point 0 := by
        cases reverse <;> simp [x,parameter,StraightChart.atParam,StraightChart.parameter]
      change x (parameter (point 0)) ∈ base
      rw [inverse]
      exact hb.1) (by
      intro point hp
      have hb := (graph (dropLast point)).mp hp.1
      have inverse : x (parameter (point 0)) = point 0 := by
        cases reverse <;> simp [x,parameter,StraightChart.atParam,StraightChart.parameter]
      change point 1 = curve (x (parameter (point 0)))
      rw [inverse]
      exact hb.2) curveLimit
  rw [row_image b (stackSource b ps) base curve graph roots stack row] at graphTrace
  exact (localTrace.trans translated).trans graphTrace.symm

theorem endpoint_condition (b : ComputableCAD.Cell model 2) (q : Poly K 2)
    (base : Set ℝ) (curve : ℝ → ℝ)
    (graph : ∀ x : Fin 2 → ℝ, x ∈ b.carrier ↔ x 0 ∈ base ∧ x 1 = curve (x 0))
    (center : ℝ) (reverse : Bool)
    (positive : ∀ t, StraightChart.atParam center reverse t ∈ base → 0 < t)
    (limitEnd : StackTraceGeometry.End)
    (limit : limitEnd.converges (fun t => curve (StraightChart.atParam center reverse t)))
    (row : ℕ) (point : Fin 3 → ℝ) (first : point 0 = center)
    (hit : point ∈ closure ((Code.lift b.code q row).carrier model)) :
    limitEnd.below (point 1) ∧ limitEnd.above (point 1) := by
  let x := StraightChart.atParam center reverse
  let parameter := StraightChart.parameter center reverse
  apply ArcGraphTrace.endpoint_condition ((Code.lift b.code q row).carrier model)
    (fun t => curve (x t)) parameter center _ _ _ _ limitEnd limit point first hit
  · cases reverse
    · exact continuous_id.sub continuous_const
    · exact continuous_const.sub continuous_id
  · cases reverse <;> simp [parameter,StraightChart.parameter]
  · intro p hp
    have hb := (graph (dropLast p)).mp hp.1
    apply positive (parameter (p 0))
    have inverse : x (parameter (p 0)) = p 0 := by
      cases reverse <;> simp [x,parameter,StraightChart.atParam,StraightChart.parameter]
    change x (parameter (p 0)) ∈ base
    rw [inverse]
    exact hb.1
  · intro p hp
    have hb := (graph (dropLast p)).mp hp.1
    have inverse : x (parameter (p 0)) = p 0 := by
      cases reverse <;> simp [x,parameter,StraightChart.atParam,StraightChart.parameter]
    change p 1 = curve (x (parameter (p 0)))
    rw [inverse]
    exact hb.2

end CertifiedTopology.CADArcRows
