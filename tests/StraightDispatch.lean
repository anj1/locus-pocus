import CertifiedTopology.ComputedTopology
import CertifiedTopology.StraightChart

open CertifiedTopology CertifiedTopology.ExecutableIsolation CertifiedTopology.ComputedTopology
open CertifiedTopology.CylindricalData CertifiedTopology.CADDecision

/-- Both open branches lie on y = x - 1/3. Their common base endpoint
has an entire vertical fiber because the input equation vanishes there. -/
def shifted (x y : Multi ℚ n) : Multi ℚ n :=
  let t := x - Multi.constant (1 / 3 : ℚ)
  t * (y - t)

def checkShifted {n : ℕ} (p q : Multi ℚ n) (x y : Fin n) : IO Unit := do
  let solution := ComputedTopology.solve RealModel.rational p q
  let indices := List.finRange solution.cells.length
  let some left := indices.find? (fun i => (solution.cells.get i).sample.point x < 1/3)
    | throw (IO.userError "missing left moving section")
  let some right := indices.find? (fun i => 1/3 < (solution.cells.get i).sample.point x)
    | throw (IO.userError "missing right moving section")
  let some ⟨sources,batch⟩ := solution.partialBoundaryLabels
    | throw (IO.userError "default dispatch did not produce a boundary batch")
  unless left ∈ sources && right ∈ sources do
    throw (IO.userError "moving sections were left to quantified fallback")
  if n == 2 then
    unless sources == Finset.univ && solution.boundaryLabels.isSome do
      throw (IO.userError "all-source interface discarded a complete planar batch")
  let mut common := false
  let mut away := false
  for piece in batch.pieces do
    let t := piece.cell.sample.point x - 1/3
    let z := piece.cell.sample.point y
    let leftLabel := decide (left ∈ piece.labels)
    let rightLabel := decide (right ∈ piece.labels)
    unless leftLabel == (decide (t ≤ 0) && z == t) &&
        rightLabel == (decide (0 ≤ t) && z == t) do
      throw (IO.userError "incorrect closure labels for the two moving sections")
    common := common || (t == 0 && z == 0)
    away := away || (t == 0 && z != 0)
  unless common && away do
    throw (IO.userError "endpoint fiber missing either its shared limit or its complement")

/-- At the vertex of y² = x - 3 there are two approaching sections from
the right and none from the left. Both directions have the same candidate. -/
def checkDirection (reverse : Bool) (counts : List ℕ) : IO Unit := do
  let x : Multi ℚ 1 := Multi.coordinate 0
  let p : ComputableCAD.Poly ℚ 1 := PolynomialData.X ^ 2 - PolynomialData.constant (x - 3)
  let cells := ComputableCAD.cad RealModel.rational 1 (ComputableCAD.project [p])
  let mut matched := 0
  for b in cells.cells.attach do
    if (StraightEndpoints.atEndpoint? b.val 3 reverse).isSome then
      matched := matched + 1
      let inv := cells.invariant b.val b.property
      let some cert := StraightChart.produce b.val [p] inv 3 reverse
        | throw (IO.userError "missing translated chart certificate")
      let windows := cert.fences.roots.map AlgebraicRoot.Root.window
      unless cert.counts.toList == counts &&
        (StraightChart.check b.val [p] inv 3 reverse windows counts).isSome do
        throw (IO.userError "wrong one-sided root counts")
      unless (StraightChart.check b.val [p] inv 3 reverse [] counts).isNone &&
        (StraightChart.check b.val [p] inv 3 reverse windows [0,1]).isNone do
        throw (IO.userError "accepted altered endpoint certificate")
  unless matched == 1 do throw (IO.userError "expected one chart per direction")

/-- A bounded section's endpoints are certified separately. -/
def checkBounded : IO Unit := do
  let x : Multi ℚ 2 := Multi.coordinate 0
  let y : Multi ℚ 2 := Multi.coordinate 1
  let p := (x-1)*(x-2)*(y-x)
  let rows := ComputableCAD.intersection RealModel.rational p 0
  let some c := rows.find? fun c => 1 < c.sample.point 0 && c.sample.point 0 < 2
    | throw (IO.userError "missing bounded section")
  let charts := StraightDispatch.fromProjection RealModel.rational [p,0] fun b =>
    StraightDispatch.sameBase b (ComputableCAD.prefixCode 1 1 c.code)
  let some form := charts.findSome? fun s => (s.lookup c.code).map StraightDispatch.Trace.form
    | throw (IO.userError "both ends of bounded section should be covered")
  for (a,z,expected) in ([(1,1,true), (1,2,false), (2,1,false), (2,2,true),
      (0,0,false), (3,3,false)] : List (ℚ × ℚ × Bool)) do
    let point := ((ExactPoint.origin RealModel.rational).extend (.rational a)).extend (.rational z)
    unless form.atSample point == expected do
      throw (IO.userError s!"wrong endpoint trace at ({a}, {z})")

/-- The translated charts must preserve algebraic endpoint coordinates and heights.
At either endpoint of the outer moving branches only y = x is a limit. -/
def checkIrrational {p q : Multi ℚ 2} (solution : Intersection RealModel.rational p q) : IO Unit := do
  let indices := List.finRange solution.cells.length
  let some left := indices.find? (fun i =>
    let a := (solution.cells.get i).sample.point 0
    a < 0 && 2 < a^2) | throw (IO.userError "missing negative outer branch")
  let some right := indices.find? (fun i =>
    let a := (solution.cells.get i).sample.point 0
    0 < a && 2 < a^2) | throw (IO.userError "missing positive outer branch")
  let some ⟨sources,batch⟩ := solution.partialBoundaryLabels
    | throw (IO.userError "no algebraic endpoint batch")
  unless left ∈ sources && right ∈ sources do
    throw (IO.userError "algebraic endpoint branches were left uncovered")
  let mut leftLimit := false
  let mut rightLimit := false
  let mut offBranch := false
  for piece in batch.pieces do
    let a := piece.cell.sample.point 0
    let z := piece.cell.sample.point 1
    let onBranch := z == a && 2 ≤ a^2
    unless decide (left ∈ piece.labels) == (onBranch && a < 0) &&
        decide (right ∈ piece.labels) == (onBranch && 0 < a) do
      throw (IO.userError "incorrect closure at algebraic endpoint height")
    if a^2 == 2 then
      leftLimit := leftLimit || (z == a && a < 0)
      rightLimit := rightLimit || (z == a && 0 < a)
      offBranch := offBranch || z != a
  unless leftLimit && rightLimit && offBranch do
    throw (IO.userError "missing algebraic endpoint witnesses")

/-- A moving third coordinate is covered by the algebraic-arc producer. -/
def checkMovingHeight {p q : Multi ℚ 3} (solution : Intersection RealModel.rational p q) : IO Unit := do
  let some moving := (List.finRange solution.cells.length).find? (fun i =>
    (solution.cells.get i).code.dimension == 1)
    | throw (IO.userError "missing moving third-coordinate section")
  let some ⟨sources,_⟩ := solution.partialBoundaryLabels
    | throw (IO.userError "no moving-height arc labels")
  unless moving ∈ sources do
    throw (IO.userError "moving-height arc was left uncovered")
  unless solution.boundaryLabels.isSome do
    throw (IO.userError "complete moving-height coverage was lost")

def main : IO Unit := do
  checkBounded
  checkDirection false [0,2]
  checkDirection true [0,0]
  let x := Multi.coordinate (0 : Fin 2)
  let y := Multi.coordinate (1 : Fin 2)
  checkIrrational (ComputedTopology.solve RealModel.rational ((x^2 - 2) * (y-x)) 0)
  checkShifted (shifted x y) 0 0 1
  IO.println "Translated forward and reversed planar traces checked"
  let x := Multi.coordinate (0 : Fin 3)
  let y := Multi.coordinate (1 : Fin 3)
  let z := Multi.coordinate (2 : Fin 3)
  checkMovingHeight (ComputedTopology.solve RealModel.rational (y-x) (z-x))
  checkShifted (shifted x y) z 0 1
  IO.println "Straight traces through a fixed third-coordinate section checked"
