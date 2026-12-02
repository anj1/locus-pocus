module

public import CertifiedTopology.StraightClosures
public import CertifiedTopology.TopologicalSpecification
public import Lean.Data.Json

@[expose] public section

namespace CertifiedTopology.ComputedTopology

open Set ExecutableIsolation CylindricalData CADDecision

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
variable {model : RealModel K}

abbrev CADCell (model : RealModel K) (n : ℕ) := ComputableCAD.Cell model n

noncomputable def carrier (cs : List (CADCell model n)) (i : Fin cs.length) : Set (Fin n → ℝ) :=
  (cs.get i).carrier

def overlap (model : RealModel K) (cells : List (CADCell model n)) (i j : Fin cells.length) : Bool :=
  i != j && fastOverlap model (cells.get i).code (cells.get j).code

theorem overlap_symm (model : RealModel K) (cells : List (CADCell model n))
    (i j : Fin cells.length) : overlap model cells i j = overlap model cells j i := by
  apply Bool.eq_iff_iff.mpr
  simp only [overlap,Bool.and_eq_true,bne_iff_ne]
  rw [fastOverlap_correct model _ _ (cells.get i).regular (cells.get j).regular
    ⟨_,(cells.get i).sample_mem⟩ ⟨_,(cells.get j).sample_mem⟩]
  rw [fastOverlap_correct model _ _ (cells.get j).regular (cells.get i).regular
    ⟨_,(cells.get j).sample_mem⟩ ⟨_,(cells.get i).sample_mem⟩]
  rw [ne_comm,inter_comm]

/-- The closure solver runs once per unordered pair. -/
def overlapTable (model : RealModel K) (cells : List (CADCell model n)) :
    Vector (Vector Bool cells.length) cells.length :=
  Vector.ofFn fun i => Vector.ofFn fun j => i < j && overlap model cells i j

def tableEdge {k : ℕ} (t : Vector (Vector Bool k) k) (i j : Fin k) : Bool :=
  if i < j then (t.get i).get j else (t.get j).get i

theorem tableEdge_correct (model : RealModel K) (cells : List (CADCell model n))
    (i j : Fin cells.length) : tableEdge (overlapTable model cells) i j = overlap model cells i j := by
  have get {k : ℕ} {A : Type} (f : Fin k → A) (i : Fin k) : (Vector.ofFn f).get i = f i := by
    simp [Vector.get]
    exact congrArg f (Fin.ext rfl)
  unfold tableEdge overlapTable
  by_cases h : i < j
  · simp [h,get]
  · by_cases h' : j < i
    · simp [h,h',get,overlap_symm model cells j i]
    · obtain rfl := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
      simp [get,overlap]

def closureTable (model : RealModel K) (cells : List (CADCell model n)) :
    ClosureComponents.ClosureIncidence (carrier cells) where
  edge := tableEdge (overlapTable model cells)
  correct i j := by
    rw [tableEdge_correct, overlap, Bool.and_eq_true, bne_iff_ne, fastOverlap_correct model _ _
      (cells.get i).regular (cells.get j).regular
      ⟨_,(cells.get i).sample_mem⟩ ⟨_,(cells.get j).sample_mem⟩]
    rfl

def componentLabels (model : RealModel K) (cells : List (CADCell model n)) :
    Vector (Fin cells.length) cells.length :=
  ClosureComponents.ClosureIncidence.computeLabels (tableEdge (overlapTable model cells))

noncomputable def locus (model : RealModel K) (p q : Multi K n) : Set (Fin n → ℝ) :=
  {x | Multi.evalHom model.hom x p = 0 ∧ Multi.evalHom model.hom x q = 0}

theorem locus_closed (model : RealModel K) (p q : Multi K n) : IsClosed (locus model p q) := by
  exact (isClosed_eq (Multi.continuous_eval model.hom p) continuous_const).inter
    (isClosed_eq (Multi.continuous_eval model.hom q) continuous_const)

def zeroSetFormula (p q : Multi K n) : Prenex K n :=
  .matrix (.and (.atom p .on) (.atom q .on))

theorem zeroSetFormula_correct (model : RealModel K) (p q : Multi K n) :
    (zeroSetFormula p q).carrier model = locus model p q := by
  ext x
  exact and_congr side_on side_on

/-- The solution is derived from the two input polynomials. Cell codes,
    closure predicates and the connected-component algorithm share that data. -/
structure Intersection (model : RealModel K) (p q : Multi K n) where
  cells : List (CADCell model n)
  nodup : cells.Nodup
  partition : ∀ x, x ∈ locus model p q ↔ ∃! c, c ∈ cells ∧ x ∈ c.carrier
  contained : ∀ c ∈ cells, c.carrier ⊆ locus model p q

def solve (model : RealModel K) (p q : Multi K n) : Intersection model p q where
  cells := ComputableCAD.intersection model p q
  nodup := ComputableCAD.intersection_nodup model p q
  partition := ComputableCAD.intersection_correct model p q
  contained c hc x hx := by
    rw [ComputableCAD.intersection_eq] at hc
    obtain ⟨hc, h⟩ := List.mem_filter.mp hc
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    have inv := (ComputableCAD.cad model n [p,q]).invariant c hc x hx
    exact ⟨side_on.mp ((inv p (by simp)).trans h.1), side_on.mp ((inv q (by simp)).trans h.2)⟩

def Intersection.refineFallback {p q : Multi K n} (a : Intersection model p q) :
    Stratification model (zeroSetFormula p q) [] := by
  refine match h : a.cells with
  | [c] => stratifyCell (zeroSetFormula p q) c ?_
  | _ => ?_
  · rw [zeroSetFormula_correct]
    ext x
    constructor
    · intro hx
      obtain ⟨d,hd,hm⟩ := ((a.partition x).mp hx).exists
      rw [h, List.mem_singleton] at hd
      exact hd ▸ hm
    · exact fun hx => a.contained c (h.symm ▸ List.mem_singleton_self c) hx
  if h : a.cells.all (fun c => c.code.dimension == 0) = true then
    refine stratifyPoints (zeroSetFormula p q) [] a.cells a.nodup ?_ ?_ ?_
    · rw [zeroSetFormula_correct]
      exact a.partition
    · rw [zeroSetFormula_correct]
      exact a.contained
    · intro c hc
      exact beq_iff_eq.mp (List.all_eq_true.mp h c hc)
  else
    exact stratifyClassified model (zeroSetFormula p q) [] {
      cells := a.cells
      nodup := a.nodup
      cover := by rw [zeroSetFormula_correct]; exact a.partition
      contained := by rw [zeroSetFormula_correct]; exact a.contained
      compatible := by simp }

def strataJson {f : Prenex K n} {constraints : List (Prenex K n)} (s : Stratification model f constraints) :
    Lean.Json :=
  let strata := s.strata
  .arr <| (List.finRange strata.length).toArray.map fun i =>
    let ci := strata.get i
    let row := s.incidenceRow i
    let closureIndices := (List.finRange strata.length).filterMap fun j =>
      if row j then some j.val else none
    Lean.Json.mkObj [
      ("dimension", Lean.toJson ci.dimension),
      ("closure", Lean.toJson closureIndices)]


namespace Intersection

variable {p q : Multi K n} (s : Intersection model p q)

theorem cover (x : Fin n → ℝ) : x ∈ locus model p q ↔ ∃ i, x ∈ carrier s.cells i := by
  constructor
  · intro h
    obtain ⟨c,hc,hx⟩ := ((s.partition x).mp h).exists
    obtain ⟨i,rfl⟩ := List.get_of_mem hc
    exact ⟨i,hx⟩
  · rintro ⟨i,hi⟩
    exact s.contained _ (List.get_mem _ _) hi

/-- Build closure labels for the original indices supported by box or straight-stack geometry. -/
def partialBoundaryLabels :=
  StraightDispatch.partial? model [p,q] s.cells.toArray.toVector (zeroSetFormula p q)

/-- The all-source interface accepts a batch only when every original row is covered. -/
def boundaryLabels : Option (BoundaryLabels.Partition model
    s.cells.toArray.toVector (zeroSetFormula p q) Finset.univ) :=
  if s.cells.isEmpty then BoundaryLabels.fromLift? model s.cells.toArray.toVector (zeroSetFormula p q)
  else do
    let ⟨sources, batch⟩ ← s.partialBoundaryLabels
    if h : sources = Finset.univ then return h ▸ batch
    else none

def incidenceWithBoundary (batch : Option (BoundaryLabels.Partition model
    s.cells.toArray.toVector (zeroSetFormula p q) Finset.univ)) :
    ClosureComponents.ClosureIncidence (carrier s.cells) := by
  match batch with
  | none => exact closureTable model s.cells
  | some a =>
    have eq (i : Fin s.cells.length) : s.cells.toArray.toVector.get i = s.cells.get i := by
      simp [Vector.get, List.get_eq_getElem]
    refine ⟨(fun i j => i != j && a.meets i j), ?_⟩
    intro i j
    rw [Bool.and_eq_true, bne_iff_ne, a.meets_correct i j (Finset.mem_univ _) (Finset.mem_univ _)]
    simp only [eq, carrier]
    constructor
    · rintro ⟨ne,x,_,hx⟩
      exact ⟨ne,x,hx⟩
    · rintro ⟨ne,x,hx⟩
      refine ⟨ne,x,?_,hx⟩
      rw [zeroSetFormula_correct]
      exact closure_minimal (s.contained _ (List.get_mem _ i)) (locus_closed model p q) hx.1

/-- Labels supply the actual first-layer cuts. Its wall equality reuses the
existing proof for new boundaries and strict dimension decrease; uncovered
sources retain quantified walls. -/
def refineWithPartial (batch : Option ((sources : Finset (Fin s.cells.length)) ×
    BoundaryLabels.Partition model s.cells.toArray.toVector (zeroSetFormula p q) sources)) :
    Stratification model (zeroSetFormula p q) [] := by
  if s.cells.length ≤ 1 || s.cells.all (fun c => c.code.dimension == 0) then exact s.refineFallback
  else
    match batch with
    | none => exact s.refineFallback
    | some ⟨sources,a⟩ =>
      let cs : Classification model (zeroSetFormula p q) [] := {
        cells := s.cells
        nodup := s.nodup
        cover := by rw [zeroSetFormula_correct]; exact s.partition
        contained := by rw [zeroSetFormula_correct]; exact s.contained
        compatible := by simp }
      have eq (i : Fin s.cells.length) : s.cells.toArray.toVector.get i = s.cells.get i := by
        simp [Vector.get, List.get_eq_getElem]
      have covered (i : Fin s.cells.length) :
          closure (s.cells.toArray.toVector.get i).carrier ⊆ (zeroSetFormula p q).carrier model := by
        rw [eq,zeroSetFormula_correct]
        exact closure_minimal (s.contained _ (List.get_mem _ i)) (locus_closed model p q)
      exact stratifyLayer model (zeroSetFormula p q) []
        (cutLayerFromWall model n (zeroSetFormula p q) [] (ThinAt.aboveAmbient (Nat.lt_succ_self _) _) cs
          a.wall (by
            have wallEq := a.wall_correct covered
            rw [wallEq]
            apply Set.iUnion_congr
            intro i
            congr 2
            all_goals simp [cs,Vector.get,List.get_eq_getElem]))

def refine : Stratification model (zeroSetFormula p q) [] := s.refineWithPartial s.partialBoundaryLabels

/-- Entries covered by a batch use labels. Only uncovered unordered pairs
reach the existing box/prefix tests and quantified fallback. -/
def incidenceWithPartial (batch : Option ((sources : Finset (Fin s.cells.length)) ×
    BoundaryLabels.Partition model s.cells.toArray.toVector (zeroSetFormula p q) sources)) :
    ClosureComponents.ClosureIncidence (carrier s.cells) := by
  match batch with
  | none => exact closureTable model s.cells
  | some ⟨sources,a⟩ =>
    let edge := fun i j => if i ∈ sources ∧ j ∈ sources then i != j && a.meets i j
      else overlap model s.cells i j
    have correct (i j : Fin s.cells.length) : edge i j = true ↔
        (ClosureComponents.graph (carrier s.cells)).Adj i j := by
      have eq (i : Fin s.cells.length) : s.cells.toArray.toVector.get i = s.cells.get i := by
        simp [Vector.get, List.get_eq_getElem]
      dsimp only [edge]
      split
      · rename_i h
        rw [Bool.and_eq_true, bne_iff_ne, a.meets_correct i j h.1 h.2]
        simp only [eq]
        constructor
        · rintro ⟨ne,x,_,hx⟩; exact ⟨ne,x,hx⟩
        · rintro ⟨ne,x,hx⟩
          refine ⟨ne,x,?_,hx⟩
          rw [zeroSetFormula_correct]
          exact closure_minimal (s.contained _ (List.get_mem _ i)) (locus_closed model p q) hx.1
      · rw [overlap, Bool.and_eq_true, bne_iff_ne, fastOverlap_correct model _ _
          (s.cells.get i).regular (s.cells.get j).regular
          ⟨_,(s.cells.get i).sample_mem⟩ ⟨_,(s.cells.get j).sample_mem⟩]
        rfl
    have symmetric (i j : Fin s.cells.length) : edge i j = edge j i := by
      apply Bool.eq_iff_iff.mpr
      rw [correct, correct]
      exact ⟨fun h => ⟨h.1.symm, inter_comm _ _ ▸ h.2⟩,
        fun h => ⟨h.1.symm, inter_comm _ _ ▸ h.2⟩⟩
    let table := Vector.ofFn fun i => Vector.ofFn fun j => i < j && edge i j
    have get {r : ℕ} {A : Type} (f : Fin r → A) (i : Fin r) : (Vector.ofFn f).get i = f i := by
      simp [Vector.get]
      exact congrArg f (Fin.ext rfl)
    refine ⟨tableEdge table, ?_⟩
    intro i j
    unfold tableEdge
    by_cases h : i < j
    · simpa [table, h, get] using correct i j
    · by_cases h' : j < i
      · simpa [table, h, h', get, symmetric j i] using correct i j
      · obtain rfl := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
        simp [table, h, get, ClosureComponents.graph]

def boundaryIncidence : ClosureComponents.ClosureIncidence (carrier s.cells) :=
  s.incidenceWithPartial s.partialBoundaryLabels

/-- Linear-size stars for realized labels, plus only the uncovered pair
obligations. Public overlap rows can expand the cliques independently. -/
def joinsWithPartial (batch : Option ((sources : Finset (Fin s.cells.length)) ×
    BoundaryLabels.Partition model s.cells.toArray.toVector (zeroSetFormula p q) sources))
    (decisions : ClosureComponents.ClosureIncidence (carrier s.cells)) :
    List (Fin s.cells.length × Fin s.cells.length) :=
  let joins := match batch with
  | none => ClosureComponents.ClosureIncidence.edges decisions.edge
  | some ⟨sources,a⟩ =>
    a.joins ++ (List.finRange s.cells.length).flatMap fun i =>
      ((List.finRange s.cells.length).filter fun j =>
        decide (i < j ∧ ¬ (i ∈ sources ∧ j ∈ sources)) && decisions.edge i j).map (fun j => (i,j))
  joins.mergeSort (fun a b => decide (a.1.val * s.cells.length + a.2.val ≤
    b.1.val * s.cells.length + b.2.val))

theorem joinsWithPartial_correct (batch : Option ((sources : Finset (Fin s.cells.length)) ×
    BoundaryLabels.Partition model s.cells.toArray.toVector (zeroSetFormula p q) sources))
    (decisions : ClosureComponents.ClosureIncidence (carrier s.cells))
    (i j : Fin s.cells.length) :
    ((s.joinsWithPartial batch decisions).foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)).get i =
      ((s.joinsWithPartial batch decisions).foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)).get j ↔
      (ClosureComponents.graph (carrier s.cells)).Reachable i j := by
  have ov (i j : Fin s.cells.length) : decisions.edge i j = true ↔
      (ClosureComponents.graph (carrier s.cells)).Adj i j := decisions.correct i j
  cases batch with
  | none =>
    let es := s.joinsWithPartial none decisions
    have member (e : Fin s.cells.length × Fin s.cells.length) : e ∈ es ↔
        (ClosureComponents.graph (carrier s.cells)).Adj e.1 e.2 := by
      rcases e with ⟨u,v⟩
      simp [es,joinsWithPartial,List.mem_mergeSort,
        ClosureComponents.ClosureIncidence.edges,List.mem_flatMap,decisions.correct]
    apply ClosureComponents.ClosureIncidence.spanningLabels_correct _ es
    · exact fun e he => (member e).mp he
    · intro u v h
      exact ClosureComponents.ClosureIncidence.join_mem_labels es (u,v) ((member (u,v)).mpr h)
  | some batch =>
    obtain ⟨sources,a⟩ := batch
    let es := s.joinsWithPartial (some ⟨sources,a⟩) decisions
    have eq (i : Fin s.cells.length) : s.cells.toArray.toVector.get i = s.cells.get i := by
      simp [Vector.get, List.get_eq_getElem]
    have residual (u v : Fin s.cells.length) (order : u < v)
        (unknown : ¬ (u ∈ sources ∧ v ∈ sources))
        (adj : (ClosureComponents.graph (carrier s.cells)).Adj u v) : (u,v) ∈ es := by
      simp only [es,joinsWithPartial,List.mem_mergeSort]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨u,List.mem_finRange u,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange v, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true ⟨order,unknown⟩,(ov u v).mpr adj⟩
    apply ClosureComponents.ClosureIncidence.spanningLabels_correct _ es
    · intro e he
      have raw := he
      simp only [es,joinsWithPartial,List.mem_mergeSort] at raw
      rcases List.mem_append.mp raw with known | unknown
      · simpa only [ClosureComponents.graph, eq, carrier] using a.joins_valid e known
      · obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp unknown
        obtain ⟨v,hv,he⟩ := List.mem_map.mp hu
        subst e
        have h := (List.mem_filter.mp hv).2
        rw [Bool.and_eq_true] at h
        exact (ov u v).mp h.2
    · intro u v adj
      by_cases known : u ∈ sources ∧ v ∈ sources
      · apply a.joins_spans es (fun e h => by
          simp only [es,joinsWithPartial,List.mem_mergeSort]
          exact List.mem_append_left _ h) u v known.1 known.2
        apply (a.meets_correct u v known.1 known.2).mpr
        obtain ⟨x,hxu,hxv⟩ := adj.2
        refine ⟨x,?_,?_,?_⟩
        · rw [zeroSetFormula_correct]
          exact closure_minimal (s.contained _ (List.get_mem _ u)) (locus_closed model p q) hxu
        · simpa only [eq,carrier] using hxu
        · simpa only [eq,carrier] using hxv
      · rcases lt_or_gt_of_ne adj.1 with order | order
        · exact ClosureComponents.ClosureIncidence.join_mem_labels es (u,v) (residual u v order known adj)
        · have unknown : ¬ (v ∈ sources ∧ u ∈ sources) := fun h => known ⟨h.2,h.1⟩
          exact (ClosureComponents.ClosureIncidence.join_mem_labels es (v,u)
            (residual v u order unknown ⟨adj.1.symm,inter_comm _ _ ▸ adj.2⟩)).symm

def sparseLabels (batch : Option ((sources : Finset (Fin s.cells.length)) ×
    BoundaryLabels.Partition model s.cells.toArray.toVector (zeroSetFormula p q) sources))
    (decisions : ClosureComponents.ClosureIncidence (carrier s.cells)) :=
  (s.joinsWithPartial batch decisions).foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)

theorem sparseLabels_correct (batch : Option ((sources : Finset (Fin s.cells.length)) ×
    BoundaryLabels.Partition model s.cells.toArray.toVector (zeroSetFormula p q) sources))
    (decisions : ClosureComponents.ClosureIncidence (carrier s.cells))
    (i j : Fin s.cells.length) :
    (s.sparseLabels batch decisions).get i = (s.sparseLabels batch decisions).get j ↔
      (ClosureComponents.graph (carrier s.cells)).Reachable i j :=
  s.joinsWithPartial_correct batch decisions i j

def labels : Vector (Fin s.cells.length) s.cells.length :=
  let batch := s.partialBoundaryLabels
  s.sparseLabels batch (s.incidenceWithPartial batch)

def closure (i : Fin s.cells.length) : Prenex K n := closureFormula model (s.cells.get i).code

theorem closure_correct (i : Fin s.cells.length) (x : Fin n → ℝ) :
    (s.closure i).holds model x ↔ x ∈ _root_.closure (carrier s.cells i) :=
  closureFormula_correct model (s.cells.get i).code (s.cells.get i).regular x

theorem component_correct (i : Fin s.cells.length) {x : Fin n → ℝ} (hx : x ∈ carrier s.cells i) :
    connectedComponentIn (locus model p q) x =
      ⋃ j : {j // s.labels.get i = s.labels.get j}, carrier s.cells j.val :=
  ClosureComponents.connectedComponentIn_eq_cells (locus_closed model p q) s.cover
    (fun j => (s.cells.get j).connected) i hx _ (s.sparseLabels_correct s.partialBoundaryLabels (s.incidenceWithPartial s.partialBoundaryLabels) i)

noncomputable def toTopologicalSpecification (s : Intersection model p q) :
    TopologicalSpecification (Fin n → ℝ) where
  pieceCount := s.cells.length
  carrier := ComputedTopology.carrier s.cells

noncomputable def toComponentSpecification (s : Intersection model p q) :
    TopologicalSpecification.Components s.toTopologicalSpecification where
  labels i := s.labels.get i

theorem toTopologicalValid (s : Intersection model p q) :
    TopologicalSpecification.Valid s.toTopologicalSpecification (locus model p q) where
  cover := s.cover
  unique x i j hi hj := by
    obtain ⟨c, _, unique⟩ := (s.partition x).mp
      (s.contained _ (List.get_mem _ _) hi)
    exact s.nodup.injective_get ((unique _ ⟨List.get_mem _ _, hi⟩).trans
      (unique _ ⟨List.get_mem _ _, hj⟩).symm)
  nonempty i := ⟨(s.cells.get i).sample.value, (s.cells.get i).sample_mem⟩
  locallyClosed i := (s.cells.get i).locallyClosed

theorem toComponentsValid (s : Intersection model p q) :
    TopologicalSpecification.Components.Valid s.toTopologicalValid s.toComponentSpecification where
  closed := locus_closed model p q
  connected i := (s.cells.get i).connected
  same_label i j := s.sparseLabels_correct s.partialBoundaryLabels (s.incidenceWithPartial s.partialBoundaryLabels) i j

end Intersection

def stratifyIntersection (model : RealModel K) (p q : Multi K n) :
    Stratification model (zeroSetFormula p q) [] := (solve model p q).refine

theorem stratifyIntersection_correct (model : RealModel K) (p q : Multi K n) (x : Fin n → ℝ) :
    x ∈ locus model p q ↔ ∃! s, s ∈ (stratifyIntersection model p q).strata ∧ x ∈ s.carrier := by
  rw [← zeroSetFormula_correct]
  exact (stratifyIntersection model p q).unique x

def indices : {n : ℕ} → Code K n → List ℕ
  | 0, .origin => []
  | n+1, .lift b _ row => indices b ++ [row]

def polynomialJson (encode : K → Lean.Json) : (n : ℕ) → Multi K n → Lean.Json
  | 0, a => encode a
  | n+1, p => .arr ((p.coefficients.map (polynomialJson encode n)).toArray)

def codeJson (encode : K → Lean.Json) : {n : ℕ} → Code K n → List Lean.Json
  | 0, .origin => []
  | n+1, .lift b p row => codeJson encode b ++ [
    Lean.Json.mkObj [("row", Lean.toJson row),
      ("ascending_coefficients", .arr ((p.coefficients.map (polynomialJson encode n)).toArray))]]

def Intersection.toJsonWithPartial {p q : Multi K n} (s : Intersection model p q)
    (batch : Option ((sources : Finset (Fin s.cells.length)) ×
      BoundaryLabels.Partition model s.cells.toArray.toVector (zeroSetFormula p q) sources))
    (encode : Option (K → Lean.Json)) : Lean.Json := Id.run do
  let cells := s.cells
  let decisions := s.incidenceWithPartial batch
  let edges := decisions.edge
  let labels := s.sparseLabels batch decisions
  return .arr <| (List.finRange cells.length).toArray.map fun i =>
    let code := (cells.get i).code
    let rows := indices code
    Lean.Json.mkObj ([
      ("rows", Lean.toJson rows),
      ("dimension", Lean.toJson code.dimension),
      ("component", Lean.toJson (labels.get i).val),
      ("closure_overlap", Lean.toJson ((List.finRange cells.length).filterMap fun j =>
        if edges i j then some j.val else none))] ++
      (encode.toList.map fun f => ("cylindrical_description", .arr (codeJson f code).toArray)))

def Intersection.toJson {p q : Multi K n} (s : Intersection model p q)
    (encode : Option (K → Lean.Json)) : Lean.Json := s.toJsonWithPartial s.partialBoundaryLabels encode

/-- Share the produced boundary partition across raw reporting and refinement. -/
def Intersection.topologyJson {p q : Multi K n} (s : Intersection model p q)
    (encode : Option (K → Lean.Json)) : Lean.Json :=
  let batch := s.partialBoundaryLabels
  Lean.Json.mkObj [("cells",s.toJsonWithPartial batch encode),
    ("strata",strataJson (s.refineWithPartial batch))]

end CertifiedTopology.ComputedTopology
