module

public import CertifiedTopology.VerticalEndpoints

@[expose] public section

namespace CertifiedTopology.VerticalBoundary
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

structure Rows (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2)) (endpoint : ExactPoint model 2) where
  forms : Fin (2*StraightLiftCertificate.sectionCount b ps+1) → SignFormula K 3
  correct : ∀ row point, dropLast point = endpoint.value →
    ((forms row).holds model point ↔ point ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model))

def produce {a : ComputableCAD.Cell model 1} {b : ComputableCAD.Cell model 2} {q : Poly K 1}
    (data : VerticalBase.Data a b q) (endpoint : VerticalEndpoints.Endpoint a data)
    (ps : List (Poly K 2)) (inv : b.Invariant (ComputableCAD.project ps)) : Option (Rows b ps endpoint.point) := do
  let cert ← VerticalGerm.produce b ps inv endpoint.point endpoint.reverse
  let q := FixedBaseGerm.candidateAt endpoint.point (stackSource b ps) endpoint.reverse
  let tags := StackTraceForms.tagsFromCounts cert.fences cert.counts (StraightLiftCertificate.sectionCount b ps)
  return ⟨fun row => StraightTraceDescent.rowFormula q cert.fences tags row,by
    classical
    intro row point baseEq
    have descended := StraightTraceDescent.rowFormula_correct model q cert.fences tags row point (by
      rw [baseEq]
      exact FixedBaseGerm.specialized_candidateAt endpoint.point (stackSource b ps) endpoint.reverse)
    apply descended.trans
    let base : Set ℝ := {t | Univariate.contains (mapSlice (fun i => (data.fences.roots.get i).value) data.shape) t}
    have fiber (x : Fin 2 → ℝ) : x ∈ b.carrier ↔ x 0 = endpoint.point.value 0 ∧ x 1 ∈ base := by
      rw [data.carrier,endpoint.point_value]
      rfl
    obtain ⟨sections,_,stack⟩ := CADArcGeometry.exists_sections b ps inv
    let roots (i : Fin (StraightLiftCertificate.sectionCount b ps)) (t : ℝ) :=
      if ht : t ∈ base then sections i ⟨![endpoint.point.value 0,t],(fiber _).mpr ⟨rfl,ht⟩⟩ else 0
    have sorted (t : ℝ) (ht : t ∈ base) : List.ofFn (fun i => roots i t) =
        sortedRoots (specialized model (stackSource b ps) ![endpoint.point.value 0,t]) := by
      simpa only [roots,dif_pos ht] using stack ⟨![endpoint.point.value 0,t],(fiber _).mpr ⟨rfl,ht⟩⟩
    have traced := VerticalRows.row_correct b ps inv endpoint.point endpoint.reverse cert base fiber
      endpoint.positive endpoint.germ roots sorted row (point 2)
    have same : ![endpoint.point.value 0,endpoint.point.value 1,point 2] = point := by
      have first := congrArg (fun x : Fin 2 → ℝ => x 0) baseEq
      have second := congrArg (fun x : Fin 2 → ℝ => x 1) baseEq
      ext i
      fin_cases i
      · exact first.symm
      · exact second.symm
      · rfl
    exact traced.trans (by rw [same])⟩

end CertifiedTopology.VerticalBoundary
