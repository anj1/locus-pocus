import CertifiedTopology.CADArcFactory

open CertifiedTopology CertifiedTopology.ExecutableIsolation CertifiedTopology.CylindricalData
open CertifiedTopology.ComputableCAD

def check {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {model : RealModel K} (a : ComputableCAD.Cell model 1) (dimension : a.code.dimension = 0)
    (b : ComputableCAD.Cell model 2) (q : Poly K 1) (j : ℕ) (code : b.code = .lift a.code q j)
    (ps : List (Poly K 2)) (inv : b.Invariant (ComputableCAD.project ps)) : IO Unit := do
  let some data := VerticalBase.produce a dimension b q j code
    | throw (IO.userError "no fixed-prefix arc geometry")
  let some selected := VerticalEndpoints.select a dimension data
    | throw (IO.userError "no fixed-prefix endpoint coverage")
  let some endpoint := selected.points.find? (fun e => !e.reverse)
    | throw (IO.userError "missing left vertical endpoint")
  let some cert := VerticalGerm.produce b ps inv endpoint.point endpoint.reverse
    | throw (IO.userError "no vertical stack certificate")
  unless cert.counts.toList == [0,2] do
    throw (IO.userError s!"wrong vertical coalescence counts: {cert.counts.toList}")
  let windows := cert.fences.roots.map AlgebraicRoot.Root.window
  unless (VerticalGerm.check b ps inv endpoint.point endpoint.reverse windows cert.counts.toList).isSome do
    throw (IO.userError "valid vertical certificate rejected")
  unless (VerticalGerm.check b ps inv endpoint.point endpoint.reverse [] cert.counts.toList).isNone do
    throw (IO.userError "accepted missing vertical endpoint")
  unless (VerticalGerm.check b ps inv endpoint.point endpoint.reverse windows [99]).isNone do
    throw (IO.userError "accepted wrong vertical root count")
  IO.println "nested algebraic vertical endpoint and corruption checks passed"

def run (ps : List (Poly ℚ 2)) : IO Unit := do
  let qs : List (Poly ℚ 1) := ComputableCAD.project ps
  let prefixDiagram := ComputableCAD.cad RealModel.rational 1 (ComputableCAD.project qs)
  let base := ComputableCAD.cad RealModel.rational 2 qs
  let some b := base.cells.attach.find? (fun b =>
    b.val.code.dimension == 1 && 0 < b.val.sample.point 0 &&
      (b.val.sample.point 0)^2 == 2 && 0 < b.val.sample.point 1 &&
      b.val.sample.point 0 < (b.val.sample.point 1)^2)
    | throw (IO.userError "missing vertical algebraic arc")
  match code : b.val.code with
  | .lift lower q j =>
    let some a := prefixDiagram.cells.attach.find? (fun a => StraightDispatch.sameBase lower a.val.code)
      | throw (IO.userError "missing fixed prefix")
    if same : StraightDispatch.baseKey lower = StraightDispatch.baseKey a.val.code then
      have equal := StraightDispatch.baseKey_injective same
      have lifted : b.val.code = .lift a.val.code q j := by rw [code,equal]
      if dimension : a.val.code.dimension = 0 then
        check a.val dimension b.val q j lifted ps (base.invariant b.val b.property)
      else throw (IO.userError "prefix is not a point")
    else throw (IO.userError "wrong prefix code")

def main : IO Unit := do
  let x := Multi.coordinate (0 : Fin 3)
  let y := Multi.coordinate (1 : Fin 3)
  let z := Multi.coordinate (2 : Fin 3)
  run [x^2-2,(y^2-x)*(z^2-(y^2-x))]
