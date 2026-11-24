import CertifiedTopology.ComputedInput

open CertifiedTopology ExecutableIsolation

def finiteCount : Roots → Option Nat
  | .all => none
  | .finite roots => some roots.length

#guard finiteCount (isolate RealModel.rational []).roots == none
#guard finiteCount (isolate RealModel.rational [1, 0, 1]).roots == some 0
def repeated : List ℚ :=
  DensePolynomial.mul (DensePolynomial.mul [-2, 0, 1] [-2, 0, 1]) [1, -2, 1]

#guard finiteCount (isolate RealModel.rational repeated).roots == some 3
#guard finiteCount (isolate RealModel.rational [0, -1, 0, 1]).roots == some 3

def nested : Option (Bool × Option Nat) := do
  let r ← ComputedInput.selectRoot RealModel.rational ⟨[-2, 0, 1], 1⟩
  let a := AlgebraicField.generator r
  let rs := isolate (AlgebraicField.realModel r) [-a, 0, 1]
  return (decide (a^ (2 : Nat) = 2 ∧ 1 < a ∧ a < 3 / 2), finiteCount rs.roots)

#guard nested == some (true, some 2)

-- At the positive root of X² - 1, X is invertible modulo the polynomial.
-- X + 1 is invertible at the selected root while vanishing at the other one.
def inversesAtSelectedRoot : Option Bool := do
  let r ← ComputedInput.selectRoot RealModel.rational ⟨[-1, 0, 1], 1⟩
  let a := AlgebraicField.generator r
  return decide (a⁻¹ = 1 ∧ (a + 1)⁻¹ = 1/2 ∧ (a - 1)⁻¹ = 0)

#guard inversesAtSelectedRoot == some true

open CADDecision

def halfOpen : Prenex ℚ 1 :=
  .matrix ((rationalCut (K := ℚ) 0 .below).not.and (rationalCut 1 .below))

def halfOpenStrata := stratify RealModel.rational halfOpen

#guard halfOpenStrata.strata.map Stratum.dimension == [1, 0]
#guard (List.finRange halfOpenStrata.strata.length).map
  (fun i => (List.finRange halfOpenStrata.strata.length).map (halfOpenStrata.incidence i)) ==
  [[true, true], [false, true]]

-- The linear factor disappears at zero and shares the repeated root at −2.
-- The cutoff itself is always a root and must be excluded from the count.
def rootCountAcrossDegreeDrop : Prenex ℚ 0 :=
  let x : Multi ℚ 1 := Multi.coordinate 0
  let y : ComputableCAD.Poly ℚ 1 := PolynomialData.X
  let p := (y - 1)^2 * (PolynomialData.constant x * y + 2)
  let hasLowerRoot := SignFormula.or (.atom x .above) (.atom (x + 2) .below)
  .forall_ (.matrix ((hasLowerRoot.and (.rootCount p 1 1)).or
    (hasLowerRoot.not.and (.rootCount p 1 0))))

#guard rootCountAcrossDegreeDrop.decideSentence RealModel.rational

def separateWitnesses : Prenex ℚ 0 :=
  let x : Multi ℚ 2 := Multi.coordinate 0
  let y : Multi ℚ 2 := Multi.coordinate 1
  let above : Prenex ℚ 1 := .exists_ (.matrix (.atom (y - x - 1) .on))
  let below : Prenex ℚ 1 := .exists_ (.matrix (.atom (y - x + 1) .on))
  .forall_ (above.both below)

#guard separateWitnesses.decideSentence RealModel.rational

-- The exact evaluation is only a prefilter. These degree-four polynomials
-- agree at the sampled coordinate, but only one is a power of q.
def projectionPowerTests : List (Multi ℚ 1) :=
  let x : Multi ℚ 1 := Multi.coordinate 0
  let q := x^2 - 1
  ComputableCAD.reduceTests [q^2, q, q^2 + x - 2]

#guard projectionPowerTests.length == 2

-- Feed the expanded degree-16 input directly to the second projection.
-- This also exercises the exceptional branches, before test factorization.
def secondProjectionDegrees : List ℕ :=
  let x : Multi ℚ 2 := Multi.coordinate 0
  let y : Multi ℚ 2 := Multi.coordinate 1
  let a := 1 - x^2 - y^2
  let b := x^2*y^2
  let p := -a*b*(a+b)^2*(a-b)^4
  (ComputableCAD.singleProgram (K := ℚ) (n := 1) p).tests.map PolynomialData.natDegree

#guard !secondProjectionDegrees.isEmpty && secondProjectionDegrees.all (· ≤ 64)

-- The first remainder of these monic quadratics has content x. When it
-- vanishes the two quadratics coincide and both simple roots survive.
def commonFiberDegree (t : ℚ) : Option ℕ :=
  let x : Multi ℚ 2 := Multi.coordinate 0
  let y : Multi ℚ 2 := Multi.coordinate 1
  let p : Multi ℚ 2 := y^2 - 1
  let q : Multi ℚ 2 := p + x*y
  let f := ComputableCAD.pairProgram (K := ℚ) (n := 1) p q
  match f.run (Multi.evalHom (RingHom.id ℚ) (fun _ => t)) with
  | .line => none
  | .empty => some 0
  | .roots _ d => some d

#guard commonFiberDegree 0 == some 2 && commonFiberDegree 1 == some 0

-- A mixed term prevents reduction to two squared coordinates. Exercise
-- projection and sample lifting together, independently of frontier refinement.
def mixedSphereCellCount : ℕ :=
  let x : Multi ℚ 3 := Multi.coordinate 0
  let y : Multi ℚ 3 := Multi.coordinate 1
  let z : Multi ℚ 3 := Multi.coordinate 2
  (ComputedTopology.solve RealModel.rational (x^2+y^2+z^2-1) (x^2*y^2-z^2+y*z)).cells.length

#guard mixedSphereCellCount == 14

-- Both projection stages of trials/sphere-symmetric-quartic.json.
def symmetricProjectionDegrees : List ℕ :=
  let x : Multi ℚ 3 := Multi.coordinate 0
  let y : Multi ℚ 3 := Multi.coordinate 1
  let z : Multi ℚ 3 := Multi.coordinate 2
  let ps : List (Multi ℚ 3) := [x^2+y^2+z^2-1, 2*(x^4+y^4+z^4)-1]
  let pp := ComputableCAD.project (K := ℚ) (n := 2) ps
  (ComputableCAD.project (K := ℚ) (n := 1) pp).map PolynomialData.natDegree

#guard !symmetricProjectionDegrees.isEmpty && symmetricProjectionDegrees.all (· ≤ 4)
