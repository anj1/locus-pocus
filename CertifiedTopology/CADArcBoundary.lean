module

public import CertifiedTopology.CADArcEndpoints

@[expose] public section

namespace CertifiedTopology.CADArcBoundary
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADStacks CADDecision
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

theorem curve_data (a : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : a.Invariant (ComputableCAD.project ps))
    (b : ComputableCAD.Cell model 2) (i : Fin (StraightLiftCertificate.sectionCount a ps))
    (code : b.code = .lift a.code (stackSource a ps) (2*i.val+1))
    (e : StraightEndpoints.RootEndpoint a)
    (cert : StraightAlgebraicChart.Certificate a ps e.root e.reverse) :
    ∃ curve : ℝ → ℝ,
      (∀ point : Fin 2 → ℝ, point ∈ b.carrier ↔
        ![point 0] ∈ a.carrier ∧ point 1 = curve (point 0)) ∧
      (StackTraceGeometry.End.ofLimit cert.fences (StraightStackLimits.assign cert.counts i.val)).converges
        (fun t => curve (StraightChart.atParam e.root.value e.reverse t)) := by
  obtain ⟨roots,stack⟩ := StraightLiftCertificate.exists_rankedRoots_count a ps inv
  have graph (point : Fin 2 → ℝ) : point ∈ b.carrier ↔
      ![point 0] ∈ a.carrier ∧ point 1 = roots i (point 0) := by
    change point ∈ b.code.carrier model ↔ _
    rw [code]
    exact CADArcGeometry.graph_from_sections a (stackSource a ps) roots stack i point
  refine ⟨roots i,graph,?_⟩
  apply StackTraceGeometry.End.ofLimit_converges cert.fences
  apply CADArcEndpoints.limit a ps inv e.root e.reverse cert roots stack i
  filter_upwards [e.germ] with t ht
  exact (CADArcGeometry.graph_from_sections a (stackSource a ps) roots stack i _).mpr ⟨ht,rfl⟩

theorem height_roots (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps)) (base : Set ℝ) (curve : ℝ → ℝ)
    (graph : ∀ point : Fin 2 → ℝ, point ∈ b.carrier ↔ point 0 ∈ base ∧ point 1 = curve (point 0)) :
    ∃ roots : Fin (StraightLiftCertificate.sectionCount b ps) → ℝ → ℝ,
      ∀ t ∈ base, List.ofFn (fun i => roots i t) =
        sortedRoots (specialized model (stackSource b ps) ![t,curve t]) := by
  classical
  obtain ⟨sections,_,stack⟩ := CADArcGeometry.exists_sections b ps inv
  let roots (i : Fin (StraightLiftCertificate.sectionCount b ps)) (t : ℝ) :=
    if ht : t ∈ base then sections i ⟨![t,curve t],(graph _).mpr ⟨ht,rfl⟩⟩ else 0
  refine ⟨roots,?_⟩
  intro t ht
  simpa only [roots,dif_pos ht] using stack ⟨![t,curve t],(graph _).mpr ⟨ht,rfl⟩⟩

structure Rows (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2)) (center : ℝ) where
  forms : Fin (2*StraightLiftCertificate.sectionCount b ps+1) → SignFormula K 3
  correct : ∀ row point, point 0 = center →
    ((forms row).holds model point ↔
      point ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model))

/-- Materialize endpoint labels for the entire higher stack. The base arc
and height stack each have one shared specialization certificate. -/
def produce (a : ComputableCAD.Cell model 1) (qs : List (Poly K 1))
    (aInv : a.Invariant (ComputableCAD.project qs))
    (b : ComputableCAD.Cell model 2) (i : Fin (StraightLiftCertificate.sectionCount a qs))
    (code : b.code = .lift a.code (stackSource a qs) (2*i.val+1))
    (ps : List (Poly K 2)) (inv : b.Invariant (ComputableCAD.project ps))
    (e : StraightEndpoints.RootEndpoint a) : Option (Rows b ps e.root.value) := by
  match StraightAlgebraicChart.produce a qs aInv e.root e.reverse with
  | none => exact none
  | some baseCert =>
    match tag : StraightStackLimits.assign baseCert.counts i.val with
    | .negativeInfinity =>
      refine some ⟨fun _ => .truth false,?_⟩
      intro row point first
      apply iff_of_false (by simp [SignFormula.holds])
      intro hit
      obtain ⟨curve,graph,limit⟩ := curve_data a qs aInv b i code e baseCert
      rw [tag] at limit
      have impossible := CADArcRows.endpoint_condition b (stackSource b ps) {t | ![t] ∈ a.carrier}
        curve graph e.root.value e.reverse e.positive .bottom limit row.val point first hit
      exact impossible.2
    | .positiveInfinity =>
      refine some ⟨fun _ => .truth false,?_⟩
      intro row point first
      apply iff_of_false (by simp [SignFormula.holds])
      intro hit
      obtain ⟨curve,graph,limit⟩ := curve_data a qs aInv b i code e baseCert
      rw [tag] at limit
      have impossible := CADArcRows.endpoint_condition b (stackSource b ps) {t | ![t] ∈ a.carrier}
        curve graph e.root.value e.reverse e.positive .top limit row.val point first hit
      exact impossible.1
    | .finite endpoint =>
      match CADArcCertificate.produce b ps inv e.root e.reverse with
      | none => exact none
      | some cert =>
        let curveCandidate := StraightAlgebraicSource.candidateAt e.root (stackSource a qs) e.reverse
        let heightCandidate := StraightAlgebraicSource.candidateAt e.root
          (show Poly K 1 from cert.elimination.eliminant.polynomial) e.reverse
        let tags := StackTraceForms.tagsFromCounts cert.fences cert.counts.val (StraightLiftCertificate.sectionCount b ps)
        let fiber := (StraightTraceDescent.equalAt curveCandidate baseCert.fences endpoint).rename Fin.castSucc
        let form := fun row => (fiber : SignFormula K 3).and
          ((StraightTraceDescent.rowFormula heightCandidate cert.fences tags row).rename
            (![0,2] : Fin 2 → Fin 3))
        refine some ⟨form,?_⟩
        intro row point first
        obtain ⟨curve,graph,limit⟩ := curve_data a qs aInv b i code e baseCert
        rw [tag] at limit
        obtain ⟨roots,stack⟩ := height_roots b ps inv {t | ![t] ∈ a.carrier} curve graph
        have finiteLimit : Tendsto (fun t => curve (StraightChart.atParam e.root.value e.reverse t))
            (𝓝[>] (0 : ℝ)) (𝓝 (baseCert.fences.roots.get endpoint).value) := limit
        have traced := CADArcRows.row_correct b ps inv e.root e.reverse cert a.code (stackSource a qs)
          (2*i.val+1) code (by omega) {t | ![t] ∈ a.carrier} curve graph e.positive e.germ
          (baseCert.fences.roots.get endpoint).value finiteLimit roots stack row (point 2)
        have xz : point ∘ (![0,2] : Fin 2 → Fin 3) = ![point 0,point 2] := by ext k; fin_cases k <;> rfl
        have xy : point ∘ Fin.castSucc = dropLast point := rfl
        have lower : dropLast (dropLast point) = ![e.root.value] := by ext k; fin_cases k; exact first
        have fiberCorrect : fiber.holds model point ↔ point 1 = (baseCert.fences.roots.get endpoint).value := by
          rw [SignFormula.rename_correct,xy]
          apply StraightTraceDescent.equalAt_correct model curveCandidate baseCert.fences endpoint
          rw [lower]
          exact StraightAlgebraicSource.specialized_candidateAt e.root (stackSource a qs) e.reverse
        have heightCorrect : ((StraightTraceDescent.rowFormula heightCandidate cert.fences tags row).rename
            (![0,2] : Fin 2 → Fin 3)).holds model point ↔
            (StackTraceForms.rowFormula cert.fences tags row).holds (AlgebraicField.realModel e.root) ![point 2] := by
          rw [SignFormula.rename_correct,xz]
          apply StraightTraceDescent.rowFormula_correct model heightCandidate cert.fences tags row
          have lower : dropLast (![point 0,point 2] : Fin 2 → ℝ) = ![e.root.value] := by
            ext k; fin_cases k; exact first
          rw [lower]
          exact StraightAlgebraicSource.specialized_candidateAt e.root
            (show Poly K 1 from cert.elimination.eliminant.polynomial) e.reverse
        change (fiber.holds model point ∧ _) ↔ _
        rw [fiberCorrect,heightCorrect]
        constructor
        · rintro ⟨second,h⟩
          have same : ![e.root.value,(baseCert.fences.roots.get endpoint).value,point 2] = point := by
            ext k; fin_cases k <;> simp [first,second]
          exact same ▸ traced.mp h
        · intro hit
          have condition := CADArcRows.endpoint_condition b (stackSource b ps) {t | ![t] ∈ a.carrier}
            curve graph e.root.value e.reverse e.positive (.finite (baseCert.fences.roots.get endpoint).value)
            limit row.val point first hit
          have second : point 1 = (baseCert.fences.roots.get endpoint).value := le_antisymm condition.2 condition.1
          refine ⟨second,traced.mpr ?_⟩
          have same : ![e.root.value,(baseCert.fences.roots.get endpoint).value,point 2] = point := by
            ext k; fin_cases k <;> simp [first,second]
          exact same.symm ▸ hit

end CertifiedTopology.CADArcBoundary
