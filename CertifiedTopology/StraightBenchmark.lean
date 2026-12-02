module

public import CertifiedTopology.StraightBoundaryLabels
public import CertifiedTopology.CADBenchmark

@[expose] public section

namespace CertifiedTopology.StraightBenchmark
open ExecutableIsolation CylindricalData CADDecision ComputableCAD
open StraightLiftCertificate

/-- Abstract the lifted base before elaborating the instrumentation. Both
routes below consume the same already lifted rows. -/
def runBase (b : ComputableCAD.Cell RealModel.rational 1) (ps : List (Poly ℚ 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (since : Nat) (quantified : Bool) : IO Unit := do
  let stack := ComputableCAD.lift b ps inv
  IO.println s!"cells: {stack.cells.length}"
  CADBenchmark.complete "lifting" since
  if quantified then
    let t ← CADBenchmark.start "quantified_closure"
    -- Compute a complete closure predicate for every original row, rather
    -- than comparing a different lift or a selected pair of easy cells.
    let traces := stack.cells.map fun c =>
      (describeCellClosure c).both endpointFiber
    let results := traces.map fun f => (classify RealModel.rational f []).cells.length
    IO.println s!"trace piece counts: {results}"
    CADBenchmark.complete "quantified_closure" t
  else
    let t ← CADBenchmark.start "normalization"
    let p := StraightSpecialization.fromHeight (show Multi ℚ 2 from stackSource b ps)
    let normalized := StraightSpecialization.normalize p
    IO.println s!"order: {normalized.1}; remaining coefficients: {normalized.2.length}"
    CADBenchmark.complete "normalization" t
    if nonempty : normalized.2 ≠ [] then
      let t ← CADBenchmark.start "isolation"
      let fences := CandidateFences.make RealModel.rational p nonempty
      IO.println s!"candidates: {fences.roots.length}; fences: {fences.cuts.toList}"
      CADBenchmark.complete "isolation" t
      let t ← CADBenchmark.start "production"
      match produceWithFences b ps inv fences with
      | none =>
        IO.println "residual rows: all (no certified germ)"
        CADBenchmark.complete "production" t
      | some cert =>
        IO.println s!"counts: {cert.counts.toList}; residual rows: 0"
        CADBenchmark.complete "production" t
        let t ← CADBenchmark.start "checking"
        let accepted := (check b ps inv (fences.roots.map AlgebraicRoot.Root.window) cert.counts.toList).isSome
        IO.println s!"accepted: {accepted}"
        CADBenchmark.complete "checking" t
        unless accepted do throw (IO.userError "producer certificate rejected")
    else throw (IO.userError "source identically zero")

def run (ps : List (Poly ℚ 1)) (quantified : Bool := false) : IO Unit := do
  let t ← CADBenchmark.start "lifting"
  match GermRootCount.choose RealModel.rational (ComputableCAD.project ps) with
  | none => throw (IO.userError "no positive base germ")
  | some base => runBase base.cell ps base.invariant t quantified

end CertifiedTopology.StraightBenchmark
