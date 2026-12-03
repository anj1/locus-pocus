module

public import CertifiedTopology.CADArcFactory
public import CertifiedTopology.CADBenchmark

@[expose] public section

namespace CertifiedTopology.CADArcBenchmark
open ExecutableIsolation CylindricalData ComputableCAD CADDecision

def runBase (b : ComputableCAD.Cell RealModel.rational 2) (ps : List (Poly ℚ 2))
    (inv : b.Invariant (ComputableCAD.project ps)) (endpoint : AlgebraicRoot.Root RealModel.rational)
    (since : Nat) (quantified : Bool) : IO Unit := do
  let stack := ComputableCAD.lift b ps inv
  IO.println s!"cells: {stack.cells.length}"
  CADBenchmark.complete "lifting" since
  if quantified then
    let t ← CADBenchmark.start "quantified_closure"
    let fiber : Prenex ℚ 3 := .matrix (.and (.atom (Multi.coordinate 0) .on) (.atom (Multi.coordinate 1) .on))
    let pieces := stack.cells.map fun c => (classify RealModel.rational ((describeCellClosure c).both fiber) []).cells.length
    IO.println s!"trace pieces: {pieces}"
    CADBenchmark.complete "quantified_closure" t
  else
    let t ← CADBenchmark.start "elimination"
    let some elimination := AlgebraicArcElimination.produce (CADArcCertificate.arcSource b) (show Multi ℚ 3 from stackSource b ps)
      | throw (IO.userError "no checked eliminant")
    IO.println s!"eliminant height degree: {elimination.eliminant.polynomial.natDegree}"
    CADBenchmark.complete "elimination" t
    let t ← CADBenchmark.start "normalization"
    let source := StraightAlgebraicSource.source endpoint (show Poly ℚ 1 from elimination.eliminant.polynomial) false
    let normalized := StraightSpecialization.normalize source
    IO.println s!"order: {normalized.1}; parameter coefficients: {normalized.2.length}"
    CADBenchmark.complete "normalization" t
    if nonempty : normalized.2 ≠ [] then
      let t ← CADBenchmark.start "isolation"
      let fences := CandidateFences.make (AlgebraicField.realModel endpoint) source nonempty
      IO.println s!"candidates: {fences.roots.length}"
      CADBenchmark.complete "isolation" t
      let t ← CADBenchmark.start "production"
      let some cert := CADArcCertificate.produceWithFences b ps inv endpoint false elimination fences
        | throw (IO.userError "uncovered arc germ")
      IO.println s!"counts: {cert.counts.val.toList}; residual rows: 0"
      CADBenchmark.complete "production" t
      let t ← CADBenchmark.start "trace_forms"
      let m := StraightLiftCertificate.sectionCount b ps
      let tags := StackTraceForms.tagsFromCounts cert.fences cert.counts.val m
      let candidate := StraightAlgebraicSource.candidateAt endpoint
        (show Poly ℚ 1 from elimination.eliminant.polynomial) false
      let costs := (List.finRange (2*m+1)).map fun row =>
        BoundaryLabels.signCost (StraightTraceDescent.rowFormula candidate cert.fences tags row)
      IO.println s!"trace rows: {costs.length}; formula cost: {costs.sum}"
      CADBenchmark.complete "trace_forms" t
      let t ← CADBenchmark.start "checking"
      let accepted := (CADArcCertificate.check b ps inv endpoint false
        (cert.fences.roots.map AlgebraicRoot.Root.window) cert.counts.val.toList).isSome
      IO.println s!"accepted: {accepted}"
      CADBenchmark.complete "checking" t
      unless accepted do throw (IO.userError "arc checker rejected producer")
    else throw (IO.userError "zero arc eliminant")

def run (ps : List (Poly ℚ 2)) (endpoint : AlgebraicRoot.Root RealModel.rational)
    (select : ComputableCAD.Cell RealModel.rational 2 → Bool) (quantified : Bool := false) : IO Unit := do
  let t ← CADBenchmark.start "lifting"
  let base := ComputableCAD.cad RealModel.rational 2 (ComputableCAD.project ps)
  let some b := base.cells.attach.find? (fun b => select b.val)
    | throw (IO.userError "no incoming algebraic arc")
  runBase b.val ps (base.invariant b.val b.property) endpoint t quantified

end CertifiedTopology.CADArcBenchmark
