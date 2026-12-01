module

public import CertifiedTopology.ClosureComponents
public import Mathlib.Topology.LocallyClosed

@[expose] public section

namespace CertifiedTopology

open Set

/-- A route-independent view of a finite topological decomposition. The pieces
    are indexed directly rather than exposing a backend's cell or stratum type. -/
structure TopologicalSpecification (X : Type) where
  pieceCount : ℕ
  carrier : Fin pieceCount → Set X

namespace TopologicalSpecification

variable {X : Type} [TopologicalSpace X]
variable {t : TopologicalSpecification X} {S : Set X}

/-- Guarantees shared by specialized cells, raw CAD cells, and refined strata.
    Closedness, connectedness, and frontier compatibility are separate capabilities. -/
structure Valid (t : TopologicalSpecification X) (S : Set X) : Prop where
  cover : ∀ x, x ∈ S ↔ ∃ i, x ∈ t.carrier i
  unique : ∀ x i j, x ∈ t.carrier i → x ∈ t.carrier j → i = j
  nonempty : ∀ i, (t.carrier i).Nonempty
  locallyClosed : ∀ i, IsLocallyClosed (t.carrier i)

theorem Valid.partition (h : Valid t S) (x : X) :
    x ∈ S ↔ ∃! i, x ∈ t.carrier i := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := (h.cover x).mp hx
    exact ⟨i, hi, fun j hj => h.unique x j i hj hi⟩
  · rintro ⟨i, hi, _⟩
    exact (h.cover x).mpr ⟨i, hi⟩

/-- Directed closure incidence for backends whose pieces satisfy the frontier
    condition. `incident i j` says that all of piece `j` lies in the closure of
    piece `i`. -/
structure Frontier (t : TopologicalSpecification X) where
  incident : Fin t.pieceCount → Fin t.pieceCount → Bool

namespace Frontier

variable {f : Frontier t}

structure Valid (v : TopologicalSpecification.Valid t S) (f : Frontier t) : Prop where
  frontier_correct : ∀ (i j : Fin t.pieceCount) x, x ∈ t.carrier j →
    (f.incident i j = true ↔ x ∈ closure (t.carrier i))

namespace Valid

variable {v : TopologicalSpecification.Valid t S}

theorem relativeClosure_eq (h : Frontier.Valid v f) (i : Fin t.pieceCount) :
    closure (t.carrier i) ∩ S =
      ⋃ j : {j // f.incident i j = true}, t.carrier j.val := by
  ext x
  constructor
  · rintro ⟨hx, hS⟩
    obtain ⟨j, hj⟩ := (v.cover x).mp hS
    exact mem_iUnion.mpr ⟨⟨j, (h.frontier_correct i j x hj).mpr hx⟩, hj⟩
  · intro hx
    obtain ⟨⟨j, hij⟩, hj⟩ := mem_iUnion.mp hx
    exact ⟨(h.frontier_correct i j x hj).mp hij, (v.cover x).mpr ⟨j, hj⟩⟩

theorem closure_eq (h : Frontier.Valid v f) (closed : IsClosed S) (i : Fin t.pieceCount) :
    closure (t.carrier i) =
      ⋃ j : {j // f.incident i j = true}, t.carrier j.val := by
  rw [← h.relativeClosure_eq i]
  exact (inter_eq_left.mpr (closure_minimal (fun _ hx =>
    (v.cover _).mpr ⟨i, hx⟩) closed)).symm

end Valid
end Frontier

/-- Connected-component labels for backends with connected pieces. Labels are
    correct exactly when they agree with reachability in the closure-intersection
    graph, rather than merely being arbitrary identifiers. -/
structure Components (t : TopologicalSpecification X) where
  labels : Fin t.pieceCount → Fin t.pieceCount

namespace Components

variable {c : Components t}

structure Valid (v : TopologicalSpecification.Valid t S) (c : Components t) : Prop where
  closed : IsClosed S
  connected : ∀ i, IsPreconnected (t.carrier i)
  same_label : ∀ i j, c.labels i = c.labels j ↔
    (ClosureComponents.graph t.carrier).Reachable i j

namespace Valid

variable {v : TopologicalSpecification.Valid t S}

theorem component_correct (h : Components.Valid v c) (i : Fin t.pieceCount)
    {x : X} (hx : x ∈ t.carrier i) :
    connectedComponentIn S x =
      ⋃ j : {j // c.labels i = c.labels j}, t.carrier j.val :=
  ClosureComponents.connectedComponentIn_eq_cells h.closed v.cover h.connected i hx _
    (h.same_label i)

end Valid
end Components
end TopologicalSpecification
end CertifiedTopology
