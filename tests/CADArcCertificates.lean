import CertifiedTopology.CADArcCertificate
import CertifiedTopology.ComputedInput

open CertifiedTopology CertifiedTopology.ExecutableIsolation CertifiedTopology.CylindricalData
open CertifiedTopology.ComputableCAD

def checkpoint (message : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn message
  out.flush

def check (ps : List (Poly ℚ 2)) (endpoint : AlgebraicRoot.Root RealModel.rational)
    (select : ComputableCAD.Cell RealModel.rational 2 → Bool)
    (expected : List ℕ) (reverse : Bool := false) : IO Unit := do
  let base := ComputableCAD.cad RealModel.rational 2 (ComputableCAD.project ps)
  let some b := base.cells.attach.find? fun b => select b.val
    | throw (IO.userError "missing curved base branch")
  let inv := base.invariant b.val b.property
  let some cert := CADArcCertificate.produce b.val ps inv endpoint reverse
    | throw (IO.userError "no curved-arc certificate")
  unless cert.counts.val.toList == expected do
    throw (IO.userError s!"wrong branch counts: {cert.counts.val.toList}")
  let windows := cert.fences.roots.map AlgebraicRoot.Root.window
  unless (CADArcCertificate.check b.val ps inv endpoint reverse windows expected).isSome do
    throw (IO.userError "rejected valid arc certificate")
  unless windows.isEmpty do
    unless (CADArcCertificate.check b.val ps inv endpoint reverse [] expected).isNone do
      throw (IO.userError "accepted missing arc endpoint")
  if 3 ≤ windows.length then
    let omitted := windows.take 1 ++ windows.drop 2
    unless (CADArcCertificate.check b.val ps inv endpoint reverse omitted expected).isNone do
      throw (IO.userError "accepted omitted zero-incoming branch candidate")
  unless (CADArcCertificate.check b.val ps inv endpoint reverse windows [99]).isNone do
    throw (IO.userError "accepted wrong arc count")
  checkpoint "curved branch counts and corruption checks passed"

def main : IO Unit := do
  let some zero := ComputedInput.selectRoot RealModel.rational ⟨[0,1],0⟩
    | throw (IO.userError "no zero endpoint")
  let x := Multi.coordinate (0 : Fin 3)
  let y := Multi.coordinate (1 : Fin 3)
  let z := Multi.coordinate (2 : Fin 3)
  let positive := fun b : ComputableCAD.Cell RealModel.rational 2 =>
    b.code.dimension == 1 && 0 < b.sample.point 0 && 0 < b.sample.point 1
  let negative := fun b : ComputableCAD.Cell RealModel.rational 2 =>
    b.code.dimension == 1 && 0 < b.sample.point 0 && b.sample.point 1 < 0
  checkpoint "checking ramified cusp"
  check [y^2-x^3,x*z-y] zero positive [0,1]
  checkpoint "checking branch-dependent finite limits"
  check [y^2-x^2,x*z-y] zero positive [0,0,0,1]
  check [y^2-x^2,x*z-y] zero negative [0,1,1,1]

  checkpoint "checking reversed ramified arc"
  let left := fun b : ComputableCAD.Cell RealModel.rational 2 =>
    b.code.dimension == 1 && b.sample.point 0 < 0 && 0 < b.sample.point 1
  check [y^2+x^3,x*z-y] zero left [0,1] true
  checkpoint "checking escape over a curved arc"
  check [y^2-x,x*z-1] zero positive [0]
  let some irrational := ComputedInput.selectRoot RealModel.rational ⟨[-2,0,1],1⟩
    | throw (IO.userError "no algebraic endpoint")
  let outer := fun b : ComputableCAD.Cell RealModel.rational 2 =>
    b.code.dimension == 1 && 0 < b.sample.point 0 && 2 < (b.sample.point 0)^2 && 0 < b.sample.point 1
  checkpoint "checking ramified arc at an irrational endpoint"
  check [y^2-(x^2-2)^3,(x^2-2)*z-y] irrational outer [0,1]
