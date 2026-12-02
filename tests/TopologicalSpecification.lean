import CertifiedTopology.AffineTopology
import CertifiedTopology.ComputedTopology

open CertifiedTopology Set

namespace CertifiedTopology.Tests

namespace TopologyArtifact

open CertifiedTopology.TopologyArtifact

variable {X C : Type} [TopologicalSpace X]
variable {a : Layout C} {carrier : C → Set X} {S : Set X}

example (h : Valid a carrier S) (x : X) :
    x ∈ S ↔ ∃! i, x ∈ carrier (a.cells.get i) :=
  h.toTopologicalValid.partition x

example (h : Valid a carrier S) (i : Fin a.cells.length) :
    closure (carrier (a.cells.get i)) =
      ⋃ j : {j // a.incident i j = true}, carrier (a.cells.get j.val) :=
  h.toFrontierValid.closure_eq h.closed i

example (h : Valid a carrier S) (i : Fin a.cells.length)
    {x : X} (hx : x ∈ carrier (a.cells.get i)) :
    connectedComponentIn S x =
      ⋃ j : {j // a.labels.get i = a.labels.get j}, carrier (a.cells.get j.val) :=
  h.toComponentsValid.component_correct i hx

end TopologyArtifact

namespace CAD

open CADDecision ComputedTopology ExecutableIsolation CylindricalData

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {model : RealModel K}
variable {f : Prenex K n} {constraints : List (Prenex K n)}

example (s : Stratification model f constraints) (x : Fin n → ℝ) :
    x ∈ f.carrier model ↔ ∃! i, x ∈ (s.strata.get i).carrier :=
  s.toTopologicalValid.partition x

example (s : Stratification model f constraints) (i : Fin s.strata.length) :
    closure (s.strata.get i).carrier ∩ f.carrier model =
      ⋃ j : {j // s.incidence i j = true}, (s.strata.get j.val).carrier :=
  s.toFrontierValid.relativeClosure_eq i

variable {p q : Multi K n}

example (s : Intersection model p q) (x : Fin n → ℝ) :
    x ∈ locus model p q ↔ ∃! i, x ∈ carrier s.cells i :=
  s.toTopologicalValid.partition x

example (s : Intersection model p q) (i : Fin s.cells.length)
    {x : Fin n → ℝ} (hx : x ∈ carrier s.cells i) :
    connectedComponentIn (locus model p q) x =
      ⋃ j : {j // s.labels.get i = s.labels.get j}, carrier s.cells j.val :=
  s.toComponentsValid.component_correct i hx

end CAD
end CertifiedTopology.Tests
