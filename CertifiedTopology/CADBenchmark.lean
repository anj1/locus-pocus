module

public import CertifiedTopology.ComputedInput

@[expose] public section

namespace CertifiedTopology.CADBenchmark
open ExecutableIsolation CylindricalData ComputedTopology

/-- Emit and flush stage boundaries, so killed processes leave useful evidence. -/
def start (name : String) : IO Nat := do
  let out ← IO.getStdout
  out.putStrLn (Lean.Json.mkObj [("event", .str "start"), ("stage", .str name)]).compress
  out.flush
  IO.monoMsNow

def complete (name : String) (since : Nat) : IO Unit := do
  let stop ← IO.monoMsNow
  let out ← IO.getStdout
  out.putStrLn (Lean.Json.mkObj [("event", .str "complete"), ("stage", .str name),
    ("milliseconds", Lean.toJson (stop - since))]).compress
  out.flush

def runSolved {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {model : RealModel K} {p q : Multi K 3} (a : Intersection model p q)
    (t : Nat) (pairwise : Bool) : IO Unit := do
  IO.println s!"cells: {a.cells.length}"
  complete "lifting" t
  let t ← start "boundary_labels"
  let batch := if pairwise then none else a.partialBoundaryLabels
  IO.println s!"geometric batch: {batch.isSome}"
  IO.println s!"geometric sources: {(batch.map fun b => b.1.card).getD 0}"
  complete "boundary_labels" t
  let t ← start "raw_overlap"
  let incidence := a.incidenceWithPartial batch
  let edges := Vector.ofFn fun i => Vector.ofFn fun j => i < j && incidence.edge i j
  IO.println s!"overlap entries: {(edges.toList.map fun row => row.toList.filter id |>.length).sum}"
  complete "raw_overlap" t
  let t ← start "refinement"
  let s := a.refineWithPartial batch
  IO.println s!"strata: {s.strata.length}"
  complete "refinement" t
  let t ← start "incidence_rows"
  IO.println (strataJson s |>.compress)
  complete "incidence_rows" t
  let t ← start "component_labels"
  let labels := a.sparseLabels batch incidence
  IO.println s!"labels: {labels.toList.map Fin.val}"
  complete "component_labels" t
/-- Keep the solved object abstract during elaboration of stage instrumentation. -/
def run {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (model : RealModel K) (p q : Multi K 3) (pairwise : Bool := false) : IO Unit := do
  let t ← start "lifting"
  runSolved (ComputedTopology.solve model p q) t pairwise

end CertifiedTopology.CADBenchmark
