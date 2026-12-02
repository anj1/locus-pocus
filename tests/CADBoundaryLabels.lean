import CertifiedTopology.ComputedInput

open CertifiedTopology CertifiedTopology.ExecutableIsolation
open CertifiedTopology.ComputedTopology

def crossing := ComputedTopology.solve RealModel.rational
  (Multi.coordinate (0 : Fin 3))
  (Multi.coordinate (1 : Fin 3) * Multi.coordinate (2 : Fin 3))

-- Compare on exactly the same lift, including component representatives.
#eval show IO Unit from do
  let a := crossing
  let batch := a.boundaryLabels
  unless batch.isSome do throw (IO.userError "expected geometric boundary labels")
  let edges := a.incidenceWithBoundary batch
  let original := tableEdge (overlapTable RealModel.rational a.cells)
  for i in List.finRange a.cells.length do
    for j in List.finRange a.cells.length do
      unless edges.edge i j == original i j do
        throw (IO.userError s!"overlap mismatch at {i.val}, {j.val}")
  let oldLabels := ClosureComponents.ClosureIncidence.computeLabels original
  let newLabels := ClosureComponents.ClosureIncidence.computeLabels edges.edge
  unless oldLabels == newLabels do throw (IO.userError "component mismatch")
  let s := a.refine
  let mut skipped := 0
  for i in List.finRange s.strata.length do
    for j in List.finRange s.strata.length do
      if s.excluded i j then
        skipped := skipped + 1
        unless !(s.incidence i j) do throw (IO.userError "excluded incidence")
  unless skipped > 0 do throw (IO.userError "assembly did not retain decisions")
  match batch with
  | none => throw (IO.userError "missing batch")
  | some b =>
    let supported := Finset.univ.filter (fun i : Fin a.cells.length => i.val % 2 == 0)
    let restricted := b.restrict supported (Finset.subset_univ _)
    let batchPartial := some ⟨supported,restricted⟩
    let mixed := a.incidenceWithPartial batchPartial
    let sparse := a.sparseLabels batchPartial mixed
    for i in List.finRange a.cells.length do
      unless sparse.get i == oldLabels.get i do
        throw (IO.userError "sparse component representative mismatch")
      for j in List.finRange a.cells.length do
        unless mixed.edge i j == original i j do
          throw (IO.userError "partial batch/fallback mismatch")
    let refined := b.refine
    for i in List.finRange refined.strata.length do
      for j in List.finRange refined.strata.length do
        unless refined.incidence i j == refined.uncachedIncidence i j do
          throw (IO.userError "boundary refinement incidence mismatch")
  IO.println s!"matched overlap and labels; {skipped} assembly decisions bypass containment"

-- The directed theorem still applies to every pair after refinement.
example (i j : Fin crossing.refine.strata.length) (x : Fin 3 → ℝ)
    (hx : x ∈ (crossing.refine.strata.get j).carrier) :
    crossing.refine.incidence i j = true ↔ x ∈ closure (crossing.refine.strata.get i).carrier :=
  crossing.refine.incidence_correct i j x hx

-- Preserve the previous numeric representative, even when it is not the
-- smallest index. Emit star joins in the same row order as public edges.
def compareHypergraph (labels : List (Finset (Fin 4))) : Bool :=
  let edges := fun i j => i != j && labels.any (fun label => decide (i ∈ label ∧ j ∈ label))
  let joins := (labels.flatMap BoundaryLabels.star).mergeSort
    (fun a b => decide (a.1.val * 4 + a.2.val ≤ b.1.val * 4 + b.2.val))
  ClosureComponents.ClosureIncidence.computeLabels edges ==
    joins.foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)

#eval show IO Unit from do
  let masks := (List.range 16).map fun mask =>
    Finset.univ.filter (fun i : Fin 4 => mask / 2^i.val % 2 == 1)
  for a in masks do
    for b in masks do
      for c in masks do
        unless compareHypergraph [a,b,c] do
          throw (IO.userError "sparse join representative differs from previous report")
  IO.println "4096 label families preserve component representatives"
