module

public import CertifiedTopology.StraightLiftCertificate

@[expose] public section

namespace CertifiedTopology.StraightLiftCertificate
open Set Filter ExecutableIsolation CylindricalData CADStacks ComputableCAD
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

/-- The semantic root rows retained by lifting, extended arbitrarily off
its base. These are proof data; the producer uses exact sample roots. -/
theorem exists_rankedRoots (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) :
    ∃ m, ∃ roots : Fin m → ℝ → ℝ, ∀ t, ![t] ∈ b.carrier →
      List.ofFn (fun i => roots i t) =
        sortedRoots (specialized model (ComputableCAD.stackSource b ps) ![t]) := by
  classical
  letI : PreconnectedSpace b.carrier := isPreconnected_iff_preconnectedSpace.mp b.connected
  obtain ⟨P,hP⟩ := ComputableCAD.exists_unionFamily b ps inv
  let sample : b.carrier := ⟨b.sample.value,b.sample_mem⟩
  let roots (i : Fin (P.roots sample).card) (t : ℝ) :=
    if ht : ![t] ∈ b.carrier then P.rootSection sample i ⟨![t],ht⟩ else 0
  refine ⟨(P.roots sample).card,roots,?_⟩
  intro t ht
  have rootValue (i : Fin (P.roots sample).card) : roots i t = P.rootSection sample i ⟨![t],ht⟩ := by
    simp only [roots,dif_pos ht]
  apply roots_eq_sorted (ComputableCAD.stackSource_spec b ps inv ⟨![t],ht⟩).1
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    rw [rootValue,rootValue]
    exact P.section_order sample ⟨![t],ht⟩ hij
  · intro z
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      rw [rootValue]
      exact (hP ⟨![t],ht⟩ _).mp
        ((P.mem_roots _ _).mp (P.section_mem sample ⟨![t],ht⟩ i))
    · intro hz
      obtain ⟨i,hi⟩ := P.exists_section sample ⟨![t],ht⟩
        ((P.mem_roots _ _).mpr ((hP ⟨![t],ht⟩ z).mpr hz))
      exact ⟨i,(rootValue i).trans hi⟩

/-- The lift already isolated this union at its exact sample. -/
def sectionCount {n : ℕ} (b : ComputableCAD.Cell model n) (ps : List (Poly K n)) : ℕ :=
  (AlgebraicRoot.unionRoots b.sample.model
    (ps.dedup.map fun f => (b.sample.fiber f).coefficients)).length

theorem exists_rankedRoots_count (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) :
    ∃ roots : Fin (sectionCount b ps) → ℝ → ℝ, ∀ t, ![t] ∈ b.carrier →
      List.ofFn (fun i => roots i t) =
        sortedRoots (specialized model (ComputableCAD.stackSource b ps) ![t]) := by
  obtain ⟨m,roots,stack⟩ := exists_rankedRoots b ps inv
  have point : ![b.sample.value 0] = b.sample.value := by ext i; fin_cases i; rfl
  have atSample := stack (b.sample.value 0) (point.symm ▸ b.sample_mem)
  rw [point] at atSample
  let polys := ps.dedup.map fun f => (b.sample.fiber f).coefficients
  let rs := AlgebraicRoot.unionRoots b.sample.model polys
  have hr := AlgebraicRoot.unionRoots_spec b.sample.model polys
  have source := ComputableCAD.stackSource_spec b ps inv ⟨b.sample.value,b.sample_mem⟩
  have sampleRoots : rs.map AlgebraicRoot.Root.value =
      sortedRoots (specialized model (ComputableCAD.stackSource b ps) b.sample.value) := by
    apply roots_eq_sorted source.1 hr.1
    intro z
    rw [hr.2,source.2]
    simp only [polys,List.mem_map,List.mem_dedup,exists_exists_and_eq_and]
    exact exists_congr fun f => and_congr_right fun _ => by rw [b.sample.fiber_correct f]
  have size : m = sectionCount b ps := by
    have eq := congrArg List.length (atSample.trans sampleRoots.symm)
    simpa only [List.length_ofFn,List.length_map,rs,polys,sectionCount] using eq
  subst m
  exact ⟨roots,stack⟩

/-- Ordered roots identify the original code's row, not merely a new
parametrized set with similar limits. -/
theorem row_carrier (b : ComputableCAD.Cell model 1) (q : Poly K 1) {m : ℕ}
    (roots : Fin m → ℝ → ℝ)
    (stack : ∀ t, ![t] ∈ b.carrier → List.ofFn (fun i => roots i t) =
      sortedRoots (specialized model q ![t])) (row : Fin (2*m+1)) :
    (Code.lift b.code q row.val).carrier model =
      (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ) ⁻¹'
        StackTraceForms.sliceCarrier {t | ![t] ∈ b.carrier} roots (StackTraceForms.rowShape row) := by
  have frame (t : ℝ) (ht : ![t] ∈ b.carrier) : realStack (specialized model q ![t]) =
      (CADStacks.frame m).map (mapSlice (fun i => roots i t)) := by
    rw [CADStacks.frame,slicesOf_map,Option.map_none,← List.ofFn_eq_map,stack t ht,slicesOf_real,realStack]
  have shape (t : ℝ) (ht : ![t] ∈ b.carrier) :
      (realStack (specialized model q ![t])).getD row.val (.sector none none) =
        mapSlice (fun i => roots i t) (StackTraceForms.rowShape row) := by
    rw [frame t ht]
    have bound : row.val < (CADStacks.frame m).length := by
      simpa [CADStacks.frame,slicesOf_length] using row.isLt
    rw [List.getD_eq_getElem _ _ (by simpa using bound),List.getElem_map]
    rfl
  ext x
  have down : dropLast x = ![x 0] := by ext i; fin_cases i; rfl
  change (dropLast x ∈ b.carrier ∧ Univariate.contains
    ((realStack (specialized model q (dropLast x))).getD row.val (.sector none none)) (x 1)) ↔
    (x 0,x 1) ∈ StackTraceForms.sliceCarrier {t | ![t] ∈ b.carrier} roots (StackTraceForms.rowShape row)
  rw [down]
  by_cases hb : ![x 0] ∈ b.carrier
  · rw [shape (x 0) hb]
    cases h : StackTraceForms.rowShape row with
    | sectionAt i =>
      simp [StackTraceForms.sliceCarrier,StackTraceGeometry.sectionCarrier,mapSlice,
        Univariate.contains,Slice.Contains,Aff.eval,hb,Homeomorph.finTwoArrow]
    | sector lo hi =>
      simp [StackTraceForms.sliceCarrier,StackTraceGeometry.sector,mapSlice,
        Univariate.contains,Slice.Contains,Aff.eval,hb,Homeomorph.finTwoArrow,Option.mem_map]
  · cases h : StackTraceForms.rowShape row <;>
      simp [hb,StackTraceForms.sliceCarrier,StackTraceGeometry.sectionCarrier,
        StackTraceGeometry.sector,Homeomorph.finTwoArrow]

/-- The computed trace formula describes the closure of the original CAD
row on the endpoint fiber. This is the local geometric certificate needed
by boundary labeling; it makes no assertion away from that fiber. -/
theorem code_row_correct (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (cert : Certificate b ps)
    (positive : ∀ t, ![t] ∈ b.carrier → 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ![t] ∈ b.carrier)
    {m : ℕ} (roots : Fin m → ℝ → ℝ)
    (stack : ∀ t, ![t] ∈ b.carrier → List.ofFn (fun i => roots i t) =
      sortedRoots (specialized model (ComputableCAD.stackSource b ps) ![t]))
    (row : Fin (2*m+1)) (height : ℝ) :
    (StackTraceForms.rowFormula cert.fences
      (StackTraceForms.tagsFromCounts cert.fences cert.counts m) row).holds model ![height] ↔
      ![0,height] ∈ closure ((Code.lift b.code (ComputableCAD.stackSource b ps) row.val).carrier model) := by
  have trace := row_correct b ps cert {t | ![t] ∈ b.carrier} positive germ roots
    (germ.mono fun t ht => stack t ht)
    (germ.mono fun t ht => (ComputableCAD.stackSource_spec b ps inv ⟨![t],ht⟩).1) row height
  rw [row_carrier b (ComputableCAD.stackSource b ps) roots stack row,
    ← Homeomorph.preimage_closure] 
  exact trace

end CertifiedTopology.StraightLiftCertificate
