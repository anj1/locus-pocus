module

public import CertifiedTopology.MultivariateData
public import CertifiedTopology.ProjectionData

@[expose] public section

namespace CertifiedTopology.ProjectionFactors

variable {K : Type} [Field K] [DecidableEq K]

/-- Long division in the last variable. Division of leading coefficients recurses
    into the coefficient ring. A failed exact division leaves the input unsplit. -/
def divideOuter {R : Type} [CommRing R] [DecidableEq R]
    (divideCoeff : R → R → Option R) (g : PolynomialData R) :
    ℕ → PolynomialData R → Option (PolynomialData R)
  | 0, f => if f = 0 then some 0 else none
  | fuel+1, f => do
    if f = 0 then return 0
    if f.natDegree < g.natDegree then none else
      let a ← divideCoeff (f.coefficients.getLastD 0) (g.coefficients.getLastD 0)
      let t := ProjectionData.term (f.natDegree - g.natDegree) a
      let q ← divideOuter divideCoeff g fuel (f - t*g)
      return t+q

def divide : {n : ℕ} → Multi K n → Multi K n → Option (Multi K n)
  | 0, f, g => if (g : K) = 0 then none else some ((show K from f)/(show K from g))
  | n+1, f, g => if g = 0 then none else divideOuter (divide (n := n)) g f.coefficients.length f

def monic {n : ℕ} (p : Multi K n) : Multi K n :=
  let a := Multi.leadingScalar p
  if a = 0 ∨ a = 1 then p else Multi.scale a⁻¹ p

def content {R : Type} [CommRing R] [DecidableEq R] (gcd : R → R → R) (p : PolynomialData R) : R :=
  p.coefficients.foldl (fun a b => if a = 1 then a else gcd a b) 0

def primitive {n : ℕ} (gcd : Multi K n → Multi K n → Multi K n)
    (p : PolynomialData (Multi K n)) : PolynomialData (Multi K n) :=
  let c := content gcd p
  if c = 0 ∨ c = 1 then monic (n := n+1) p
  else monic (n := n+1) <| ((p.coefficients.mapM (fun a => divide a c)).map
    PolynomialData.ofCoefficients).getD p

/-- A primitive pseudo-remainder sequence computes candidate common factors
    over a polynomial coefficient ring without accumulating powers of contents. -/
def primitiveGCD {n : ℕ} (gcd : Multi K n → Multi K n → Multi K n) :
    ℕ → PolynomialData (Multi K n) → PolynomialData (Multi K n) → PolynomialData (Multi K n)
  | 0, f, _ => f
  | fuel+1, f, g =>
    if g = 0 then f else if g.natDegree = 0 then 1 else
      let r := ProjectionData.pseudoRemainder g.natDegree g (f.natDegree+1-g.natDegree) f
      primitiveGCD gcd fuel g (primitive gcd r)

def gcd : {n : ℕ} → Multi K n → Multi K n → Multi K n
  | 0, f, g => if f = 0 ∧ g = 0 then 0 else 1
  | 1, f, g => monic (n := 1) (PolynomialData.ofCoefficients
      (DensePolynomial.gcd (R := K) f.coefficients g.coefficients))
  | n+2, f, g =>
    if f = 0 then monic g else if g = 0 then monic f else
      let gcdCoeff := gcd (n := n+1)
      let c := gcdCoeff (content gcdCoeff f) (content gcdCoeff g)
      let a := primitive gcdCoeff f
      let b := primitive gcdCoeff g
      let h := if a.natDegree < b.natDegree then primitiveGCD gcdCoeff (a.natDegree+2) b a
               else primitiveGCD gcdCoeff (b.natDegree+2) a b
      monic (n := n+2) (PolynomialData.constant c * h)

/-- Separate the factors at the first multiplicity where their exponents differ.
    The two arguments are the repeated part and the current squarefree layer. -/
def multiplicityFactor {n : ℕ} : ℕ → Multi K n → Multi K n → Multi K n
  | 0, _, w => w
  | fuel+1, g, w => Id.run do
    let v := gcd g w
    let some a := divide w v | return w
    if (Multi.constantValue a).isNone then return a
    let some rest := divide g v | return w
    return multiplicityFactor fuel rest v

/-- Strip coefficient content before differentiating. A polynomial independent
    of its outer variable is split in its own variables. -/
def splitCandidate : {n : ℕ} → Multi K n → Multi K n
  | 0, _ => 1
  | n+1, p =>
    if p.natDegree = 0 then PolynomialData.constant (splitCandidate (p.coefficient 0))
    else
      let c := content (gcd (n := n)) p
      if (Multi.constantValue c).isNone then PolynomialData.constant c
      else
        let g := gcd (n := n+1) p p.derivative
        if (Multi.constantValue g).isSome then 1 else
          match divide (n := n+1) p g with
          | none => g
          | some w => multiplicityFactor (p.natDegree+1) g w

/-- Only exact, proper product identities enter the recursive split. -/
def checkedSplit {n : ℕ} (p : Multi K n) :
    Option {qr : Multi K n × Multi K n // qr.1 * qr.2 = p} := do
  if (Multi.constantValue p).isSome then none else
    let g := splitCandidate p
    if (Multi.constantValue g).isSome then none else
      let h ← divide p g
      if (Multi.constantValue h).isSome then none else
        if eq : g*h = p then some ⟨(g,h),eq⟩ else none

def factors {n : ℕ} : ℕ → (p : Multi K n) → {fs : List (Multi K n) // fs.prod = p}
  | 0, p => ⟨[p], by simp⟩
  | fuel+1, p =>
    match checkedSplit p with
    | none => ⟨[p], by simp⟩
    | some qr =>
      let a := factors fuel qr.val.1
      let b := factors fuel qr.val.2
      ⟨a.val ++ b.val, (List.prod_append ..).trans ((congrArg₂ (· * ·) a.property b.property).trans qr.property)⟩

end CertifiedTopology.ProjectionFactors
