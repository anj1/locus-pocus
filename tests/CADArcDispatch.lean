import CertifiedTopology.ComputedTopology

open CertifiedTopology CertifiedTopology.ExecutableIsolation CertifiedTopology.CylindricalData
open CertifiedTopology.ComputedTopology

def checkpoint (message : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn message
  out.flush

def check {p q : Multi ℚ 3} (solution : Intersection RealModel.rational p q) (frontier : Bool := false) : IO Unit := do
  checkpoint s!"raw cells: {solution.cells.length}"
  let some ⟨sources,batch⟩ := solution.partialBoundaryLabels
    | throw (IO.userError "no automatic algebraic-arc labels")
  unless sources.card == solution.cells.length do
    throw (IO.userError s!"uncovered arc rows: {solution.cells.length-sources.card}")
  let some origin := batch.pieces.find? (fun p =>
    p.cell.sample.point 0 == 0 && p.cell.sample.point 1 == 0 && p.cell.sample.point 2 == 0)
    | throw (IO.userError "no certified origin piece")
  let all := List.finRange solution.cells.length
  for i in all do
    let code := (solution.cells.get i).code
    match code with
    | .lift base _ _ =>
      if base.dimension == 1 then
        unless i ∈ origin.labels do
          throw (IO.userError "missing finite cusp/branch endpoint")
  let labels := solution.sparseLabels (some ⟨sources,batch⟩) (solution.incidenceWithPartial (some ⟨sources,batch⟩))
  unless (labels.toList.map Fin.val).all (· == 0) do
    throw (IO.userError "arc components did not join their endpoint")
  checkpoint "automatic algebraic-arc closures and components checked"
  if frontier then
    checkpoint "constructing directed frontier refinement"
    let strata := solution.refineWithPartial (some ⟨sources,batch⟩)
    checkpoint s!"frontier strata: {strata.strata.length}"
    let mut proper := 0
    for i in List.finRange strata.strata.length do
      unless strata.incidence i i do throw (IO.userError "missing self incidence")
      for j in List.finRange strata.strata.length do
        if i != j && strata.incidence i j then
          unless (strata.strata.get j).dimension < (strata.strata.get i).dimension do
            throw (IO.userError "directed frontier failed dimension descent")
          proper := proper+1
    unless 4 ≤ proper do throw (IO.userError "missing cusp/axis frontier incidences")
    checkpoint "all directed frontier decisions materialized"


def checkEscape {p q : Multi ℚ 3} (solution : Intersection RealModel.rational p q) : IO Unit := do
  let some ⟨sources,batch⟩ := solution.partialBoundaryLabels
    | throw (IO.userError "missing vertical escape labels")
  unless sources.card == solution.cells.length do
    throw (IO.userError "uncovered reversed vertical germ")
  let labels := solution.sparseLabels (some ⟨sources,batch⟩) (solution.incidenceWithPartial (some ⟨sources,batch⟩))
  unless (labels.toList.map Fin.val).eraseDups.length == 2 do
    throw (IO.userError "escaped branches were incorrectly joined")
  checkpoint "vertical escape directions and separate components checked"

def main (args : List String) : IO Unit := do
  let x := Multi.coordinate (0 : Fin 3)
  let y := Multi.coordinate (1 : Fin 3)
  let z := Multi.coordinate (2 : Fin 3)
  checkpoint "checking public cusp route"
  check (ComputedTopology.solve RealModel.rational (y^2-x^3) (x*z-y)) (args.contains "--frontier")

  checkpoint "checking vertical coalescence route"
  check (ComputedTopology.solve RealModel.rational x (y*(z^2-y)))

  checkpoint "checking both vertical escape directions"
  checkEscape (ComputedTopology.solve RealModel.rational x (y*z-1))
