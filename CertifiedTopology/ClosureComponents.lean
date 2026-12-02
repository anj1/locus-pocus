module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Connected.Basic

@[expose] public section

namespace CertifiedTopology.ClosureComponents

open Set

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Edges join cells whose closures meet in the ambient space. -/
def graph (cells : Fin n → Set X) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (closure (cells i) ∩ closure (cells j)).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The union of the cells in a graph component is the actual connected
    component. The proof uses a finite closed cover by cell closures. -/
theorem connectedComponentIn_eq_closures {cells : Fin n → Set X} {S : Set X}
    (hclosed : IsClosed S)
    (hcover : ∀ x, x ∈ S ↔ ∃ j : Fin n, x ∈ cells j)
    (hconn : ∀ j, IsPreconnected (cells j))
    (i : Fin n) {x : X} (hx : x ∈ cells i) :
    connectedComponentIn S x =
      ⋃ j : {j // (graph cells).Reachable i j}, closure (cells j.val) := by
  classical
  let G := graph cells
  let C := fun j : Fin n => closure (cells j)
  let U := ⋃ j : {j // G.Reachable i j}, C j.val
  let V := ⋃ j : {j // ¬ G.Reachable i j}, C j.val
  change connectedComponentIn S x = U
  have hsub (j : Fin n) : C j ⊆ S :=
    closure_minimal (fun _ hp => (hcover _).mpr ⟨j, hp⟩) hclosed
  have hxi : x ∈ C i := subset_closure hx
  have pc (j : Fin n) : IsPreconnected (C j) := (hconn j).closure
  have hreach (j : Fin n) (h : G.Reachable i j) :
      C j ⊆ connectedComponentIn S x := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact (pc i).subset_connectedComponentIn hxi (hsub i)
    | @tail a b _ hab ih =>
      obtain ⟨y, hya, hyb⟩ := hab.2
      rw [connectedComponentIn_eq (ih hya)]
      exact (pc b).subset_connectedComponentIn hyb (hsub b)
  apply Subset.antisymm
  · have hU : IsClosed U := isClosed_iUnion_of_finite fun _ => isClosed_closure
    have hV : IsClosed V := isClosed_iUnion_of_finite fun _ => isClosed_closure
    have dj : Disjoint U V := by
      refine disjoint_left.mpr fun y hyu hyv => ?_
      obtain ⟨⟨j, hj⟩, hyj⟩ := mem_iUnion.mp hyu
      obtain ⟨⟨k, hk⟩, hyk⟩ := mem_iUnion.mp hyv
      by_cases eq : j = k
      · exact hk (eq ▸ hj)
      · exact hk (hj.trans (SimpleGraph.Adj.reachable (G := G) ⟨eq, y, hyj, hyk⟩))
    have huv : S ⊆ U ∪ V := by
      intro y hy
      obtain ⟨j, hj⟩ := (hcover y).mp hy
      by_cases e : G.Reachable i j
      · exact Or.inl (mem_iUnion.mpr ⟨⟨j,e⟩, subset_closure hj⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩, subset_closure hj⟩)
    have xu : x ∈ U := mem_iUnion.mpr ⟨⟨i, SimpleGraph.Reachable.refl i⟩, hxi⟩
    have xS := hsub i hxi
    intro y hy
    by_contra hyu
    have hyV : y ∈ V :=
      (huv (connectedComponentIn_subset S x hy)).resolve_left hyu
    have hn := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
      U V hU hV ((connectedComponentIn_subset S x).trans huv)
      ⟨x, mem_connectedComponentIn xS, xu⟩ ⟨y, hy, hyV⟩
    obtain ⟨z, _, hzu, hzv⟩ := hn
    exact disjoint_left.mp dj hzu hzv
  · exact iUnion_subset fun j => hreach j.val j.property


/-- A checker can supply closure intersections for every pair of output cells. -/
structure ClosureIncidence (cells : Fin n → Set X) where
  edge : Fin n → Fin n → Bool
  correct : ∀ i j, edge i j = true ↔ (graph cells).Adj i j

namespace ClosureIncidence

variable {cells : Fin n → Set X}

/-- The total mathematical incidence table. A computational backend can
    instead supply Boolean entries and certify them in `correct`. -/
noncomputable def fromClosures (cells : Fin n → Set X) : ClosureIncidence cells := by
  classical
  exact ⟨fun i j => decide ((graph cells).Adj i j), fun _ _ => by simp⟩

def merge {n : ℕ} (labels : Vector (Fin n) n) (e : Fin n × Fin n) :
    Vector (Fin n) n :=
  if labels.get e.1 = labels.get e.2 then labels
  else Vector.ofFn fun k => if labels.get k = labels.get e.2 then labels.get e.1 else labels.get k

private theorem get_ofFn {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  exact congrArg f (Fin.ext rfl)

private theorem merge_old {n : ℕ} (labels : Vector (Fin n) n) (e : Fin n × Fin n)
    {i j : Fin n} (h : labels.get i = labels.get j) :
    (merge labels e).get i = (merge labels e).get j := by
  simp only [merge]
  split <;> simp only [get_ofFn, h]

private theorem merge_edge {n : ℕ} (labels : Vector (Fin n) n) (e : Fin n × Fin n) :
    (merge labels e).get e.1 = (merge labels e).get e.2 := by
  simp only [merge]
  split <;> simp_all [get_ofFn]

private theorem merge_sound {n : ℕ} {G : SimpleGraph (Fin n)} (labels : Vector (Fin n) n)
    (e : Fin n × Fin n) (he : G.Adj e.1 e.2)
    (sound : ∀ i j, labels.get i = labels.get j → G.Reachable i j)
    {i j : Fin n} (h : (merge labels e).get i = (merge labels e).get j) :
    G.Reachable i j := by
  simp only [merge] at h
  split at h
  · exact sound i j h
  · simp only [get_ofFn] at h
    split_ifs at h with hi hj hj
    · exact sound i j (hi.trans hj.symm)
    · exact (sound i e.2 hi).trans (he.reachable.symm.trans (sound e.1 j h))
    · exact (sound i e.1 h).trans (he.reachable.trans (sound e.2 j hj.symm))
    · exact sound i j h

def edges {n : ℕ} (edge : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (edge i)).map (fun j => (i, j))

/-- Merge labels once per edge. This computes components from the checked
    incidence matrix without enumerating graph walks. -/
def computeLabels {n : ℕ} (edge : Fin n → Fin n → Bool) : Vector (Fin n) n :=
  (edges edge).foldl merge (Vector.ofFn id)

def labels (d : ClosureIncidence cells) : Vector (Fin n) n := computeLabels d.edge

private theorem fold_sound {n : ℕ} {G : SimpleGraph (Fin n)}
    (es : List (Fin n × Fin n)) (valid : ∀ e ∈ es, G.Adj e.1 e.2)
    (initial : Vector (Fin n) n)
    (sound : ∀ i j, initial.get i = initial.get j → G.Reachable i j) :
    ∀ i j, (es.foldl merge initial).get i = (es.foldl merge initial).get j → G.Reachable i j := by
  induction es generalizing initial with
  | nil => exact sound
  | cons e es ih =>
    exact ih (fun e h => valid e (List.mem_cons_of_mem _ h)) _
      (fun i j h => merge_sound initial e (valid e (by simp)) sound h)

private theorem fold_preserves {n : ℕ} (es : List (Fin n × Fin n))
    (initial : Vector (Fin n) n) {i j : Fin n} (h : initial.get i = initial.get j) :
    (es.foldl merge initial).get i = (es.foldl merge initial).get j := by
  induction es generalizing initial with
  | nil => exact h
  | cons e es ih => exact ih _ (merge_old initial e h)

private theorem fold_merges {n : ℕ} (es : List (Fin n × Fin n))
    (initial : Vector (Fin n) n) (e : Fin n × Fin n) (he : e ∈ es) :
    (es.foldl merge initial).get e.1 = (es.foldl merge initial).get e.2 := by
  induction es generalizing initial with
  | nil => simp at he
  | cons f es ih =>
    rcases List.mem_cons.mp he with rfl | h
    · exact fold_preserves es _ (merge_edge initial e)
    · exact ih _ h

/-- A sparse list of certified graph edges is enough: completeness requires
that every graph edge's endpoints are connected by the emitted joins, not
that the list enumerates every edge. -/
theorem spanningLabels_correct (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n))
    (valid : ∀ e ∈ es, G.Adj e.1 e.2)
    (spans : ∀ i j, G.Adj i j →
      (es.foldl merge (Vector.ofFn id)).get i = (es.foldl merge (Vector.ofFn id)).get j)
    (i j : Fin n) :
    (es.foldl merge (Vector.ofFn id)).get i = (es.foldl merge (Vector.ofFn id)).get j ↔
      G.Reachable i j := by
  constructor
  · apply fold_sound es valid (Vector.ofFn id)
    intro a b h
    have : a = b := by simpa only [get_ofFn, id_eq] using h
    subst b
    exact SimpleGraph.Reachable.refl a
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => rfl
    | @tail a b _ hab ih => exact ih.trans (spans a b hab)

/-- Every emitted join remains merged after the whole list is processed. -/
theorem join_mem_labels (es : List (Fin n × Fin n)) (e : Fin n × Fin n) (he : e ∈ es) :
    (es.foldl merge (Vector.ofFn id)).get e.1 = (es.foldl merge (Vector.ofFn id)).get e.2 :=
  fold_merges es _ e he

theorem computeLabels_correct (G : SimpleGraph (Fin n)) (edge : Fin n → Fin n → Bool)
    (correct : ∀ i j, edge i j = true ↔ G.Adj i j) (i j : Fin n) :
    (computeLabels edge).get i = (computeLabels edge).get j ↔ G.Reachable i j := by
  have mem (e : Fin n × Fin n) : e ∈ edges edge ↔ G.Adj e.1 e.2 := by
    rcases e with ⟨u,v⟩
    simp [edges, List.mem_flatMap, correct]
  constructor
  · unfold computeLabels
    apply fold_sound (edges edge) (fun _ h => (mem _).mp h)
      (Vector.ofFn id) _ i j
    intro a b h
    have : a = b := by simpa only [get_ofFn, id_eq] using h
    subst b
    exact SimpleGraph.Reachable.refl a
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => rfl
    | @tail a b _ hab ih =>
      exact ih.trans (fold_merges (edges edge) (Vector.ofFn id) (a,b) ((mem _).mpr hab))


theorem same_label (d : ClosureIncidence cells) (i j : Fin n) :
    d.labels.get i = d.labels.get j ↔ (graph cells).Reachable i j :=
  computeLabels_correct _ _ d.correct i j

end ClosureIncidence

/-- For a closed locus, cells bearing one label form the connected
    component of every point in those cells. -/
theorem connectedComponentIn_eq_cells {cells : Fin n → Set X} {S : Set X}
    (hclosed : IsClosed S) (cover : ∀ x, x ∈ S ↔ ∃ j, x ∈ cells j)
    (hconn : ∀ j, IsPreconnected (cells j)) (i : Fin n) {x : X} (hx : x ∈ cells i)
    (selected : Fin n → Prop)
    (correct : ∀ j, selected j ↔ (graph cells).Reachable i j) :
    connectedComponentIn S x =
      ⋃ j : {j // selected j}, cells j.val := by
  rw [connectedComponentIn_eq_closures hclosed cover hconn i hx]
  ext y
  simp only [mem_iUnion, Subtype.exists, exists_prop, correct]
  constructor
  · rintro ⟨j, hj, hy⟩
    have sub : closure (cells j) ⊆ S :=
      closure_minimal (fun _ h => (cover _).mpr ⟨j, h⟩) hclosed
    obtain ⟨k, hk⟩ := (cover y).mp (sub hy)
    refine ⟨k, hj.trans ?_, hk⟩
    by_cases eq : j = k
    · subst k
      exact SimpleGraph.Reachable.refl j
    · exact SimpleGraph.Adj.reachable (G := graph cells) ⟨eq, y, hy, subset_closure hk⟩
  · rintro ⟨j, hj, hy⟩
    exact ⟨j, hj, subset_closure hy⟩

theorem ClosureIncidence.component_correct {cells : Fin n → Set X} {S : Set X}
    (d : ClosureIncidence cells) (hclosed : IsClosed S) (cover : ∀ x, x ∈ S ↔ ∃ j, x ∈ cells j)
    (hconn : ∀ j, IsPreconnected (cells j)) (i : Fin n) {x : X} (hx : x ∈ cells i) :
    connectedComponentIn S x =
      ⋃ j : {j // d.labels.get i = d.labels.get j}, cells j.val :=
  connectedComponentIn_eq_cells hclosed cover hconn i hx _ (d.same_label i)

end CertifiedTopology.ClosureComponents
