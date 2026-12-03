import CertifiedTopology.AlgebraicArcElimination
import CertifiedTopology.CandidateFences

open CertifiedTopology CertifiedTopology.ExecutableIsolation

def check (q : Multi ℚ 2) (p : Multi ℚ 3) (candidates : ℕ) : IO Unit := do
  let some cert := AlgebraicArcElimination.produce q p
    | throw (IO.userError "no checked arc eliminant")
  let source := StraightSpecialization.fromHeight cert.eliminant.polynomial
  unless (StraightSpecialization.candidates RealModel.rational source).length == candidates do
    throw (IO.userError "wrong finite arc candidates")

-- The limiting polynomial follows both branches of the cusp. Removing a
-- different, wholly nullified component must not discard either branch.
def main : IO Unit := do
  let x := Multi.coordinate (0 : Fin 2)
  let y := Multi.coordinate (1 : Fin 2)
  let a := Multi.coordinate (0 : Fin 3)
  let b := Multi.coordinate (1 : Fin 3)
  let z := Multi.coordinate (2 : Fin 3)
  check (y^2-x^3) (a*z-b) 1
  check (y^2-x^2) (a*z-b) 2
  check ((y-1)*(y^2-x^3)) ((b-1)*(a*z-b)) 1
  check ((y-1)^2*(y^2-x^3)) ((b-1)*(a*z-b)) 1
  check (y^2-x) (a*z-1) 0
  IO.println "checked curved-arc eliminants, nullified components, and escape"
