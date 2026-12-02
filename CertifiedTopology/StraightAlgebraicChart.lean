module

public import CertifiedTopology.StraightAlgebraicSource
public import CertifiedTopology.StraightEndpoints
public import CertifiedTopology.StraightTraceDescent

@[expose] public section

namespace CertifiedTopology.StraightAlgebraicChart

open Set Filter ExecutableIsolation AlgebraicRoot CylindricalData ComputableCAD CADStacks
open scoped Topology

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

/-- Isolate limiting heights in the exact field of the endpoint. The counts
still refer to the original CAD and are shared by every row. -/
structure Certificate (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (r : Root model) (reverse : Bool) where
  fences : CandidateFences.System (AlgebraicField.realModel r)
    (StraightAlgebraicSource.source r (stackSource b ps) reverse)
  counts : Vector ℕ (fences.roots.length + 1)
  checked : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, counts.get i =
    countBelow (sortedRoots (specialized model (stackSource b ps)
      ![StraightChart.atParam r.value reverse t])) (fences.cuts.get i : ℝ)

def produce (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (r : Root model) (reverse : Bool) :
    Option (Certificate b ps r reverse) := by
  let p := StraightAlgebraicSource.source r (stackSource b ps) reverse
  if nonempty : (StraightSpecialization.normalize p).2 ≠ [] then
    let fences := CandidateFences.make (AlgebraicField.realModel r) p nonempty
    let cuts := fences.cuts.map fun (q : ℚ) => (Multi.constant (q : K) : Multi K 1)
    match GermRootCount.countsOnGerm (fun c => ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ![StraightChart.atParam r.value reverse t] ∈ c.carrier) (StraightEndpoints.splitAtRoot r)
        (fun c => StraightEndpoints.atRoot? c r reverse) b ps inv cuts with
    | none => exact none
    | some result =>
      refine some ⟨fences,result.val,?_⟩
      obtain ⟨c,_,germ,checked⟩ := result.property
      filter_upwards [germ] with t ht i
      simpa [cuts,Vector.get] using checked i _ ht
  else exact none

def check (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (r : Root model) (reverse : Bool)
    (windows : List Window) (counts : List ℕ) : Option (Certificate b ps r reverse) := do
  let cert ← produce b ps inv r reverse
  if cert.fences.roots.map Root.window == windows && cert.counts.toList == counts then
    some cert
  else none

abbrev RowTraces (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1)) (r : Root model) :=
  (row : Fin (2 * StraightLiftCertificate.sectionCount b ps + 1)) →
    {f : CADDecision.SignFormula K 2 // ∀ z : ℝ, f.holds model ![r.value,z] ↔
      ![r.value,z] ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model)}

/-- Express the extension-field trace as a formula in the original base and
height coordinates. The candidate polynomial and the rational fences are
shared by all rows of the original stack. -/
def traceRows (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (r : Root model) (reverse : Bool)
    (positive : ∀ t, ![StraightChart.atParam r.value reverse t] ∈ b.carrier → 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ![StraightChart.atParam r.value reverse t] ∈ b.carrier) :
    Option (RowTraces b ps r) := do
  let cert ← produce b ps inv r reverse
  let tags := StackTraceForms.tagsFromCounts cert.fences cert.counts (StraightLiftCertificate.sectionCount b ps)
  let q := StraightAlgebraicSource.candidateAt r (stackSource b ps) reverse
  return fun row => ⟨StraightTraceDescent.rowFormula q cert.fences tags row,by
    intro z
    have down : dropLast (![r.value,z] : Fin 2 → ℝ) = ![r.value] := by
      ext i
      fin_cases i
      rfl
    apply (StraightTraceDescent.rowFormula_correct model q cert.fences tags row ![r.value,z] (by
      rw [down]
      exact StraightAlgebraicSource.specialized_candidateAt r (stackSource b ps) reverse)).trans
    obtain ⟨roots,stack⟩ := StraightLiftCertificate.exists_rankedRoots_count b ps inv
    exact StraightChart.row_of_counts b ps inv r.value reverse cert.fences cert.counts cert.checked
      (StraightAlgebraicSource.eval_source r (stackSource b ps) reverse) positive germ roots stack row z⟩

end CertifiedTopology.StraightAlgebraicChart
