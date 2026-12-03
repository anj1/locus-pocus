import CertifiedTopology.ComputedInput

open CertifiedTopology CertifiedTopology.CADDecision CertifiedTopology.SimplicialConstruction
open CertifiedTopology.ExecutableIsolation CertifiedTopology.CylindricalData

namespace SimplicialConstructionTest

/-- The fiber in zero ambient dimensions contains its unique point exactly
    when the parameter is positive. -/
def family : Prenex ℚ (1+0) := .matrix (.atom (Multi.coordinate 0) .above)

def limits : SearchLimits := { vertices := 1, arithmeticDepth := 0, booleanDepth := 0 }

def emitCost (l : Construction ℚ 1 0) := 1 + l.vertices

def catalog : Catalog ℚ 1 0 :=
  derivedCatalog family (limits.constructions family) (fun _ => 2) emitCost

def check : IO Unit := do
  let model := RealModel.rational
  unless (catalog.compile model family 0).result.isNone do
    throw <| IO.userError "no single construction works on both fibers"
  let some tree := (limits.generate family (fun _ => 2) emitCost).result
    | throw <| IO.userError "the coefficient sign suffices"
  unless (catalog.problem model family).cost tree == 4 do
    throw <| IO.userError "one observation and the vertex realize the worst-case cost"
  for (parameter, vertices) in [((-1 : ℚ), 0), (0, 0), (1, 1)] do
    let a := (ExactPoint.origin model).extend (.rational parameter)
    unless (specialize a tree).map Construction.vertices == some vertices do
      throw <| IO.userError s!"incorrect fiber at {parameter}"

open CertifiedTopology.ComputedInput

/-- The complete sparse-input path, with a genuine three-coordinate equation. -/
def checkQuadrics : IO Unit := do
  let norm : List (SparseTerm 1) := [⟨2,0,0,.inl 1⟩, ⟨0,2,0,.inl 1⟩, ⟨0,0,2,.inl 1⟩]
  let parameter : List (SparseTerm 1) := [⟨0,0,0,.inr 0⟩]
  let some tree := (generateStrategy norm parameter limits (fun _ => 1)
      (fun l => 1 + l.vertices)).result | throw <| IO.userError "missing strategy for squared norm"
  unless tree.height == 1 do throw <| IO.userError "expected one coefficient observation"
  for (u, vertices) in [((-2 : ℚ), 0), (0, 1), (2, 0)] do
    let point := (ExactPoint.origin RealModel.rational).extend (.rational u)
    unless (specialize point tree).map Construction.vertices == some vertices do
      throw <| IO.userError s!"incorrect squared-norm fiber at {u}"

/-- Exercise actual word output, including its incidence data, and metered
    exact arithmetic on the nonrational specialization sqrt(2). -/
def checkCosted : IO Unit := do
  let norm : List (SparseTerm 1) := [⟨2,0,0,.inl 1⟩, ⟨0,2,0,.inl 1⟩, ⟨0,0,2,.inl 1⟩]
  let parameter : List (SparseTerm 1) := [⟨0,0,0,.inr 0⟩]
  let target := symbolicEquations norm parameter
  let D := limits.costedCatalog target
  let compiled := compileSimplicial norm parameter limits
  let some tree := compiled.result | throw <| IO.userError "costed compiler found no tree"
  let expectedCalls := (1 + D.leaves.length) *
    OptimalStrategy.regionVisits D.tests.length (limits.depth D)
  unless compiled.decisions == expectedCalls && D.leaves.length ≤ limits.candidateBound 1 3 do
    throw <| IO.userError "incorrect compilation query or catalog count"
  let some radical := coefficients [⟨[-2,0,1],1⟩] | throw <| IO.userError "invalid root fixture"
  let zero := (ExactPoint.origin RealModel.rational).extend (.rational (0 : ℚ))
  let negative := (ExactPoint.origin RealModel.rational).extend (.rational (-1 : ℚ))
  let mut largest := 0
  for (a, vertices) in [(radical,0),(zero,1),(negative,0)] do
    let (emitted, work) := specializeMetered a tree
    let some out := emitted | throw <| IO.userError "missing metered output"
    let facePrefix := if vertices == 1 then [1,1,3,1,1,0,0] else [1,0,3,0,0]
    unless out.construction.vertices == vertices && facePrefix.isPrefixOf out.words &&
        out.words.length == emitWords out.construction && out.words.length ≤ limits.wordBound target &&
        out.words.length < work && work ≤ limits.workBound target do
      throw <| IO.userError s!"incorrect simplicial data or metering for {vertices} vertices"
    largest := max largest work
  unless largest == (D.problem RealModel.rational target).cost tree do
    throw <| IO.userError "worst charge should occur on one of these sign classes"

/-- Check the quadratic chart at the pole, on an unbounded line, at the
    same chart point with a different coefficient, and off the sphere. -/
def checkCompactEquations : IO Unit := do
  let parameter : List (SparseTerm 1) := [⟨1,0,0,.inl 1⟩, ⟨0,0,0,.inr 0⟩]
  let plane : List (SparseTerm 1) := [⟨0,0,1,.inl 1⟩]
  let d := compactDegree parameter plane
  let value (ts : List (SparseTerm 1)) (c : ℚ) (z : Fin 4 → ℚ) :=
    Multi.evalHom (RingHom.id ℚ) (Fin.append ![c] z) ((ts.map (SparseTerm.homogeneous d)).sum)
  let onSphere (z : Fin 4 → ℚ) :=
    Multi.evalHom (RingHom.id ℚ) z (CompactRealization.spherePolynomial 3) == 0
  let onFiber (c : ℚ) (z : Fin 4 → ℚ) :=
    onSphere z && value parameter c z == 0 && value plane c z == 0
  unless d == 2 && onFiber 7 0 && onFiber (-1) ![1/3,1/3,0,1/3] &&
      !onFiber 1 ![1/3,1/3,0,1/3] && !onFiber (-1) ![1,1,0,1] do
    throw <| IO.userError "incorrect homogenized equations for an affine line"

/-- An unused trailing parameter forces separation to pass through the
    projection to the prefix. The unaugmented projection sees only x²−1
    in the varying coordinate and gives the same sign at −2 and 2. -/
def checkSeparatedRanks : IO Unit := do
  let f : Prenex ℚ (2+0) := .matrix (.rootCount (PolynomialData.X^2 - 1) (Multi.coordinate 0) 2)
  let signs := fun (ps : List (Multi ℚ 2)) (x : ℚ) =>
    ps.map fun p => side (Multi.evalHom (RingHom.id ℚ) ![x,0] p) 0
  unless signs f.projection (-2) == signs f.projection 2 do
    throw <| IO.userError "fixture requires disconnected coefficient regions with identical raw signs"
  let qs := SignDetermination.formulaTests [f]
  unless signs qs (-2) != signs qs 2 do
    throw <| IO.userError "the coefficient observations must distinguish opposite outer intervals"
  let some tree := (limits.generate f (fun _ => 1) (fun l => 1 + l.vertices)).result
    | throw <| IO.userError "covering constructions must yield a strategy"
  for (x, vertices) in [((-2 : ℚ),0), (0,0), (1,0), (2,1)] do
    let s := ((ExactPoint.origin RealModel.rational).extend (.rational x)).extend (.rational 0)
    unless (specialize s tree).map Construction.vertices == some vertices do
      throw <| IO.userError s!"wrong complex on root-rank fiber at {x}"

end SimplicialConstructionTest

def main : IO Unit := do
  SimplicialConstructionTest.check
  SimplicialConstructionTest.checkQuadrics
  SimplicialConstructionTest.checkCosted
  SimplicialConstructionTest.checkCompactEquations
  SimplicialConstructionTest.checkSeparatedRanks
