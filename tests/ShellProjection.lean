import CertifiedTopology.ShellProjection
import CertifiedTopology.ClosedDescriptions

open CertifiedTopology CertifiedTopology.CADDecision CertifiedTopology.ExecutableIsolation CertifiedTopology.CylindricalData

def heightEq (r : AlgebraicRoot.Root RealModel.rational) (q : ℚ) : Bool :=
  let sample := (AlgebraicRoot.rootSample RealModel.rational r).val
  let point := (ExactPoint.origin RealModel.rational).extend sample
  (SignFormula.atom (Multi.coordinate 0 - Multi.constant q) .on).atSample point

def main (args : List String) : IO Unit := do
  let m := (args.head?.bind String.toNat?).getD 2
  if m = 0 then throw (IO.userError "sector count must be positive")
  let linear := args.contains "linear"
  let x := Multi.coordinate (0 : Fin 3)
  let y := Multi.coordinate (1 : Fin 3)
  let z := Multi.coordinate (2 : Fin 3)
  let source := x*z - (if linear then y else y^2)
  let boundaries := (List.range (m+1)).map fun i => y-Multi.constant ((i : ℚ)/m)*x
  let projection := ShellProjection.projectSide ![(0 : ℚ),0] 0 (source :: boundaries)
  IO.println s!"projection polynomials: {projection.length}"
  let polynomials := ShellProjection.candidatePolynomials projection
  IO.println s!"candidate degrees: {polynomials.map PolynomialData.natDegree}"
  let heights := ShellProjection.candidateHeights RealModel.rational projection
  IO.println s!"candidate heights: {heights.length}"
  if linear then
    unless heights.length == m+1 && (List.range (m+1)).all
      (fun i => heights.any (fun r => heightEq r ((i : ℚ)/m))) do
      throw (IO.userError "surviving subdivision height was lost")
  else
    unless heights.length == 1 && heights.all (fun r => heightEq r 0) do
      throw (IO.userError "vanishing angular distinctions survived in endpoint candidates")
  IO.println "shell projection candidate fixture checked"
