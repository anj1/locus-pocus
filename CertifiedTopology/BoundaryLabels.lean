module

public import CertifiedTopology.CADStratification
public import CertifiedTopology.ClosureComponents

@[expose] public section

namespace CertifiedTopology.BoundaryLabels
open Set ExecutableIsolation CylindricalData CADDecision
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K} {n k : ℕ}

/-- A realized label set has one exact witness shared by all its members. -/
structure Piece (model : RealModel K) (n k : ℕ) where
  cell : ComputableCAD.Cell model n
  labels : Finset (Fin k)
  inside : Finset (Fin k)

/-- Coverage is relative to both a target and an explicit batch of source cells.
Absence outside this target is deliberately not asserted. -/
structure Partition (model : RealModel K) (cells : Vector (ComputableCAD.Cell model n) k)
    (target : Prenex K n) (sources : Finset (Fin k)) where
  pieces : List (Piece model n k)
  nodup : (pieces.map Piece.cell).Nodup
  cover : ∀ x, x ∈ target.carrier model ↔ ∃! p, p ∈ pieces ∧ x ∈ p.cell.carrier
  contained : ∀ p ∈ pieces, p.cell.carrier ⊆ target.carrier model
  valid : ∀ p ∈ pieces, ∀ x ∈ p.cell.carrier, ∀ i ∈ sources,
    i ∈ p.labels ↔ x ∈ closure (cells.get i).carrier
  inside_valid : ∀ p ∈ pieces, ∀ x ∈ p.cell.carrier, ∀ i ∈ sources,
    i ∈ p.inside ↔ x ∈ (cells.get i).carrier

namespace Partition
variable {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
variable {sources : Finset (Fin k)} (a : Partition model cells target sources)

/-- Weakening a batch preserves its target coverage but asserts nothing
about source indices removed from the batch. -/
def restrict (sub : Finset (Fin k)) (included : sub ⊆ sources) : Partition model cells target sub where
  pieces := a.pieces
  nodup := a.nodup
  cover := a.cover
  contained := a.contained
  valid p hp x hx i hi := a.valid p hp x hx i (included hi)
  inside_valid p hp x hx i hi := a.inside_valid p hp x hx i (included hi)

theorem commonWitness (p : Piece model n k) (hp : p ∈ a.pieces) :
    ∃ x ∈ target.carrier model, ∀ i ∈ sources, i ∈ p.labels →
      x ∈ closure (cells.get i).carrier := by
  exact ⟨p.cell.sample.value, a.contained p hp p.cell.sample_mem,
    fun i hi h => (a.valid p hp _ p.cell.sample_mem i hi).mp h⟩

/-- Clique emission is symmetric; it is not directed stratum incidence. -/
def meets (i j : Fin k) : Bool :=
  a.pieces.any fun p => decide (i ∈ p.labels ∧ j ∈ p.labels)

theorem meets_correct (i j : Fin k) (hi : i ∈ sources) (hj : j ∈ sources) :
    a.meets i j = true ↔
      (target.carrier model ∩ (closure (cells.get i).carrier ∩ closure (cells.get j).carrier)).Nonempty := by
  rw [meets, List.any_eq_true]
  constructor
  · rintro ⟨p,hp,h⟩
    rw [decide_eq_true_eq] at h
    obtain ⟨x,hx,all⟩ := a.commonWitness p hp
    exact ⟨x,hx,all i hi h.1,all j hj h.2⟩
  · rintro ⟨x,hx,hxi,hxj⟩
    obtain ⟨p,hp,hxp⟩ := ((a.cover x).mp hx).exists
    exact ⟨p,hp,decide_eq_true (And.intro
      ((a.valid p hp x hxp i hi).mpr hxi) ((a.valid p hp x hxp j hj).mpr hxj))⟩

/-- A negative answer becomes global only with coverage of every possible meeting. -/
theorem globally_disjoint (i j : Fin k) (hi : i ∈ sources) (hj : j ∈ sources)
    (coverage : closure (cells.get i).carrier ∩ closure (cells.get j).carrier ⊆ target.carrier model)
    (absent : a.meets i j = false) : Disjoint (closure (cells.get i).carrier) (closure (cells.get j).carrier) := by
  apply disjoint_left.mpr
  intro x hxi hxj
  have h := (a.meets_correct i j hi hj).mpr ⟨x,coverage ⟨hxi,hxj⟩,hxi,hxj⟩
  rw [absent] at h
  contradiction
end Partition

/-- Emit one join per non-representative member, instead of a clique. -/
def star (label : Finset (Fin k)) : List (Fin k × Fin k) :=
  match label.sort (· ≤ ·) with
  | [] => []
  | r :: tail => tail.map (fun i => (r,i))

theorem star_valid (label : Finset (Fin k)) (e : Fin k × Fin k) (he : e ∈ star label) :
    e.1 ∈ label ∧ e.2 ∈ label ∧ e.1 ≠ e.2 := by
  unfold star at he
  split at he
  · simp at he
  · rename_i r tail h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have nodup := label.sort_nodup (· ≤ ·)
    rw [h] at nodup
    have first : r ∈ label := (Finset.mem_sort _).mp (h ▸ List.mem_cons_self)
    have second : i ∈ label := (Finset.mem_sort _).mp (h ▸ List.mem_cons_of_mem _ hi)
    exact ⟨first,second,fun eq => (List.nodup_cons.mp nodup).1 (by change r = i at eq; exact eq ▸ hi)⟩

theorem star_spans (label : Finset (Fin k)) (es : List (Fin k × Fin k))
    (included : ∀ e ∈ star label, e ∈ es) (i j : Fin k)
    (hi : i ∈ label) (hj : j ∈ label) :
    (es.foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)).get i =
      (es.foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)).get j := by
  have all (i : Fin k) (hi : i ∈ label) : i ∈ label.sort (· ≤ ·) := (Finset.mem_sort _).mpr hi
  cases h : label.sort (· ≤ ·) with
  | nil => simpa [h] using all i hi
  | cons r tail =>
    have joined (i : Fin k) (hi : i ∈ label) :
        (es.foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)).get r =
          (es.foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)).get i := by
      have mem := all i hi
      rw [h, List.mem_cons] at mem
      rcases mem with rfl | mem
      · rfl
      · apply ClosureComponents.ClosureIncidence.join_mem_labels es (r,i)
        apply included
        simp only [star,h]
        exact List.mem_map.mpr ⟨i,mem,rfl⟩
    exact (joined i hi).symm.trans (joined j hj)

def Partition.joins {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources) : List (Fin k × Fin k) :=
  a.pieces.flatMap fun p => star (p.labels ∩ sources)

theorem Partition.joins_valid {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources)
    (e : Fin k × Fin k) (he : e ∈ a.joins) :
    (ClosureComponents.graph (fun i => (cells.get i).carrier)).Adj e.1 e.2 := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
  obtain ⟨hi,hj,ne⟩ := star_valid _ e he
  obtain ⟨x,_,common⟩ := a.commonWitness p hp
  exact ⟨ne,x,common _ (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hi).1,
    common _ (Finset.mem_inter.mp hj).2 (Finset.mem_inter.mp hj).1⟩

theorem Partition.joins_spans {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources)
    (es : List (Fin k × Fin k)) (included : ∀ e ∈ a.joins, e ∈ es)
    (i j : Fin k) (hi : i ∈ sources) (hj : j ∈ sources) (meet : a.meets i j = true) :
    (es.foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)).get i =
      (es.foldl ClosureComponents.ClosureIncidence.merge (Vector.ofFn id)).get j := by
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp meet
  rw [decide_eq_true_eq] at h
  apply star_spans (p.labels ∩ sources) es _ i j
    (Finset.mem_inter.mpr ⟨h.1,hi⟩) (Finset.mem_inter.mpr ⟨h.2,hj⟩)
  intro e he
  exact included e (List.mem_flatMap.mpr ⟨p,hp,he⟩)

/-- A representation cost, independent of input polynomial classes. In
particular a quantified fallback is expensive, while large root-source
products also count against an otherwise quantifier-free representation. -/
def polynomialCost : (n : ℕ) → Multi K n → ℕ
  | 0, _ => 1
  | n+1, p => (p.coefficients.length+1)^3 + (p.coefficients.map (polynomialCost n)).sum

def signCost : SignFormula K n → ℕ
  | .truth _ => 1
  | .atom p _ => 1 + polynomialCost n p
  | .not a => 1 + signCost a
  | .and a b => 1 + signCost a + signCost b
  | .or a b => 1 + signCost a + signCost b
  | .rootCount p cut _ => 1000 + polynomialCost (n+1) p + polynomialCost n cut

def formulaCost : {n : ℕ} → Prenex K n → ℕ
  | _, .matrix a => signCost a
  | _, .exists_ a => 1000000 + formulaCost a
  | _, .forall_ a => 1000000 + formulaCost a
  | _, .and a b => 1 + formulaCost a + formulaCost b
  | _, .or a b => 1 + formulaCost a + formulaCost b

/-- Certified trace pieces replace known closure predicates in the wall.
Unknown sources keep their existing exact closure description. -/
def Partition.traceBoundaryFor {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources) (i : Fin k) : Prenex K n :=
  if i ∈ sources then
    Prenex.union ((a.pieces.filter (fun p => i ∈ p.labels ∧ i ∉ p.inside)).map
      (fun p => describeCell p.cell))
  else (describeCellClosure (cells.get i)).subtract (describeCell (cells.get i))

/-- Select a cheaper exact wall representation without introducing input
recognizers. Labels still remove empty boundaries and supply geometric
cuts whenever the alternative is an expensive quantified closure. -/
def Partition.boundaryFor {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources) (i : Fin k) : Prenex K n :=
  let traced := a.traceBoundaryFor i
  let fallback := (describeCellClosure (cells.get i)).subtract (describeCell (cells.get i))
  if formulaCost traced < formulaCost fallback then traced else fallback

def Partition.wall {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources) : Prenex K n :=
  Prenex.union ((List.finRange k).map a.boundaryFor)

theorem Partition.traceBoundaryFor_correct {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources)
    (covered : ∀ i, closure (cells.get i).carrier ⊆ target.carrier model) (i : Fin k) :
    (a.traceBoundaryFor i).carrier model = closure (cells.get i).carrier \ (cells.get i).carrier := by
  unfold traceBoundaryFor
  split
  · rename_i hi
    ext x
    simp only [Prenex.carrier_union,mem_iUnion,exists_prop,List.mem_map]
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,hx⟩
      obtain ⟨hp,label⟩ := List.mem_filter.mp hp
      rw [decide_eq_true_eq] at label
      rw [describeCell_correct] at hx
      exact ⟨(a.valid p hp x hx i hi).mp label.1,
        fun h => label.2 ((a.inside_valid p hp x hx i hi).mpr h)⟩
    · rintro ⟨hx,away⟩
      obtain ⟨p,⟨hp,hxp⟩,_⟩ := (a.cover x).mp (covered i hx)
      have label := (a.valid p hp x hxp i hi).mpr hx
      have outside : i ∉ p.inside := fun h => away ((a.inside_valid p hp x hxp i hi).mp h)
      refine ⟨_,⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true ⟨label,outside⟩⟩,rfl⟩,?_⟩
      rw [describeCell_correct]
      exact hxp
  · rw [Prenex.carrier_subtract,describeCellClosure_correct,describeCell_correct]

theorem Partition.boundaryFor_correct {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources)
    (covered : ∀ i, closure (cells.get i).carrier ⊆ target.carrier model) (i : Fin k) :
    (a.boundaryFor i).carrier model = closure (cells.get i).carrier \ (cells.get i).carrier := by
  dsimp only [boundaryFor]
  split
  · exact a.traceBoundaryFor_correct covered i
  · rw [Prenex.carrier_subtract,describeCellClosure_correct,describeCell_correct]

theorem Partition.wall_correct {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources)
    (covered : ∀ i, closure (cells.get i).carrier ⊆ target.carrier model) :
    a.wall.carrier model = ⋃ i, closure (cells.get i).carrier \ (cells.get i).carrier := by
  ext x
  simp only [wall,Prenex.carrier_union,mem_iUnion,exists_prop,List.mem_map]
  constructor
  · rintro ⟨_,⟨i,_,rfl⟩,hx⟩
    exact ⟨i,(congrArg (x ∈ ·) (a.boundaryFor_correct covered i)).mp hx⟩
  · rintro ⟨i,hx⟩
    exact ⟨_,⟨i,List.mem_finRange i,rfl⟩,(congrArg (x ∈ ·) (a.boundaryFor_correct covered i)).mpr hx⟩

/-- Substitute a checked local trace only on its covered target. The
uncovered part of the closure remains an explicit solver obligation. -/
def Partition.closureFor {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources) (i : Fin k) : Prenex K n :=
  if i ∈ sources then
    (Prenex.union ((a.pieces.filter (fun p => i ∈ p.labels)).map (fun p => describeCell p.cell))).either
      ((describeCellClosure (cells.get i)).subtract target)
  else describeCellClosure (cells.get i)

theorem Partition.closureFor_correct {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources) (i : Fin k) :
    (a.closureFor i).carrier model = closure (cells.get i).carrier := by
  unfold closureFor
  split
  · rename_i hi
    ext x
    simp only [Prenex.carrier_either,Prenex.carrier_subtract,describeCellClosure_correct,
      Prenex.carrier_union,mem_union,mem_sdiff,mem_iUnion,exists_prop,List.mem_map]
    constructor
    · rintro (⟨_,⟨p,hp,rfl⟩,hx⟩ | ⟨hx,_⟩)
      · obtain ⟨hp,label⟩ := List.mem_filter.mp hp
        rw [decide_eq_true_eq] at label
        rw [describeCell_correct] at hx
        exact (a.valid p hp x hx i hi).mp label
      · exact hx
    · intro hx
      by_cases covered : x ∈ target.carrier model
      · obtain ⟨p,⟨hp,hxp⟩,_⟩ := (a.cover x).mp covered
        left
        refine ⟨_,⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true ((a.valid p hp x hxp i hi).mpr hx)⟩,rfl⟩,?_⟩
        rw [describeCell_correct]
        exact hxp
      · exact Or.inr ⟨hx,covered⟩
  · exact describeCellClosure_correct _

/-- Preserve constant raw-closure labels as constraints when refining new pieces.
The existing dimension descent certifies their new boundaries as well. -/
def Partition.classification {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources) :
    Classification model target
      (((List.finRange k).filter (fun i => i ∈ sources)).map (fun i => describeCellClosure (cells.get i))) := by
  refine ⟨a.pieces.map Piece.cell,a.nodup,?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨p,⟨hp,hxp⟩,unique⟩ := (a.cover x).mp hx
      refine ⟨p.cell,⟨List.mem_map_of_mem hp,hxp⟩,?_⟩
      rintro c ⟨hc,hxc⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
      exact congrArg Piece.cell (unique q ⟨hq,hxc⟩)
    · rintro ⟨c,⟨hc,hxc⟩,_⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
      exact a.contained p hp hxc
  · intro c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact a.contained p hp
  · intro c hc g hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    have hi := of_decide_eq_true (List.mem_filter.mp hi).2
    rw [describeCellClosure_correct]
    by_cases label : i ∈ p.labels
    · exact Or.inl fun x hx => (a.valid p hp x hx i hi).mp label
    · exact Or.inr (disjoint_left.mpr fun x hx hy => label ((a.valid p hp x hx i hi).mpr hy))

def Partition.refine {cells : Vector (ComputableCAD.Cell model n) k} {target : Prenex K n}
    {sources : Finset (Fin k)} (a : Partition model cells target sources) :=
  stratifyClassified model target _ a.classification

/-- Test an original description at the exact sample without constructing
an unused description of the newly lifted cell. -/
def atCellSample (c : ComputableCAD.Cell model n) (f : Prenex K n) : Bool :=
  match f with
  | .matrix g => g.atSample c.sample
  | f => (describeCell c).inside model f

theorem atCellSample_correct (c : ComputableCAD.Cell model n) (f : Prenex K n)
    (compatible : c.carrier ⊆ f.carrier model ∨ Disjoint c.carrier (f.carrier model))
    {x : Fin n → ℝ} (hx : x ∈ c.carrier) :
    atCellSample c f = true ↔ x ∈ f.carrier model := by
  have compat : (Stratum.ofCell c).carrier ⊆ f.carrier model ∨
      Disjoint (Stratum.ofCell c).carrier (f.carrier model) := by
    simpa only [Stratum.ofCell_carrier] using compatible
  have member : x ∈ (Stratum.ofCell c).carrier := (Stratum.ofCell_carrier c).symm ▸ hx
  have checked := Stratification.checkContainment_correct (Stratum.ofCell c) f compat member
  cases f <;> exact checked

/-- A geometric producer: classify all supplied quantifier-free closure descriptions
in one batch, then label from exact samples. No source-pair closure queries occur.
The descriptions can be supplied by the existing box geometry of the lift. -/
def geometric (model : RealModel K) (cells : Vector (ComputableCAD.Cell model n) k)
    (target : Prenex K n) (sources : Finset (Fin k))
    (forms : Vector (SignFormula K n) k)
    (correct : ∀ i ∈ sources, (Prenex.matrix (forms.get i)).carrier model = closure (cells.get i).carrier) :
    Partition model cells target sources := by
  let indices := (List.finRange k).filter (fun i => i ∈ sources)
  let constraints := (indices.map fun i => Prenex.matrix (forms.get i)) ++
    (indices.map fun i => describeCell (cells.get i))
  let cs := classify model target constraints
  let piece (c : ComputableCAD.Cell model n) : Piece model n k :=
    ⟨c, sources.filter (fun i => (forms.get i).atSample c.sample),
      sources.filter (fun i => atCellSample c (describeCell (cells.get i)))⟩
  refine ⟨cs.cells.map piece,?_,?_,?_,?_,?_⟩
  · simpa [List.map_map, piece, Function.comp_def] using cs.nodup
  · intro x
    constructor
    · intro hx
      obtain ⟨c,⟨hc,hxc⟩,unique⟩ := (cs.cover x).mp hx
      refine ⟨piece c,⟨List.mem_map_of_mem hc,hxc⟩,?_⟩
      rintro p ⟨hp,hxp⟩
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
      exact congrArg piece (unique d ⟨hd,hxp⟩)
    · rintro ⟨p,⟨hp,hxp⟩,_⟩
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      exact cs.contained c hc hxp
  · intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact cs.contained c hc
  · intro p hp x hx i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    change i ∈ sources.filter _ ↔ _
    rw [Finset.mem_filter, and_iff_right hi, ← correct i hi]
    have compatible := cs.compatible c hc (.matrix (forms.get i))
      (List.mem_append_left _ (List.mem_map.mpr
        ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩, rfl⟩))
    rw [SignFormula.atSample_correct]
    change c.sample.value ∈ (Prenex.matrix (forms.get i)).carrier model ↔ _
    rcases compatible with contained | disjoint
    · exact ⟨fun _ => contained hx, fun _ => contained c.sample_mem⟩
    · exact iff_of_false (fun h => disjoint_left.mp disjoint c.sample_mem h)
        (fun h => disjoint_left.mp disjoint hx h)
  · intro p hp x hx i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    change i ∈ sources.filter _ ↔ _
    rw [Finset.mem_filter, and_iff_right hi]
    have compatibility := cs.compatible c hc (describeCell (cells.get i))
      (List.mem_append_right _ (List.mem_map.mpr
        ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩,rfl⟩))
    simpa only [describeCell_correct] using
      (atCellSample_correct c (describeCell (cells.get i)) compatibility hx)

/-- A producer for a genuine boundary target. A trace formula is required
to describe a source closure only on that target; it need not describe the
entire ambient closure. Source cells disjoint from the target have empty
ownership labels, so their ranked cell formulas need not be reclassified. -/
def onBoundary (model : RealModel K) (cells : Vector (ComputableCAD.Cell model n) k)
    (target : Prenex K n) (sources : Finset (Fin k)) (forms : Vector (SignFormula K n) k)
    (correct : ∀ i ∈ sources, ∀ x ∈ target.carrier model,
      (forms.get i).holds model x ↔ x ∈ closure (cells.get i).carrier)
    (outside : ∀ i ∈ sources, Disjoint (target.carrier model) (cells.get i).carrier) :
    Partition model cells target sources := by
  let indices := (List.finRange k).filter (fun i => i ∈ sources)
  let cs := classify model target (indices.map fun i => Prenex.matrix (forms.get i))
  let piece (c : ComputableCAD.Cell model n) : Piece model n k :=
    ⟨c,sources.filter (fun i => (forms.get i).atSample c.sample),∅⟩
  refine ⟨cs.cells.map piece,?_,?_,?_,?_,?_⟩
  · simpa [List.map_map,piece,Function.comp_def] using cs.nodup
  · intro x
    constructor
    · intro hx
      obtain ⟨c,⟨hc,hxc⟩,unique⟩ := (cs.cover x).mp hx
      refine ⟨piece c,⟨List.mem_map_of_mem hc,hxc⟩,?_⟩
      rintro p ⟨hp,hxp⟩
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
      exact congrArg piece (unique d ⟨hd,hxp⟩)
    · rintro ⟨p,⟨hp,hxp⟩,_⟩
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
      exact cs.contained c hc hxp
  · intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact cs.contained c hc
  · intro p hp x hx i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    change i ∈ sources.filter _ ↔ _
    rw [Finset.mem_filter,and_iff_right hi]
    have compatibility := cs.compatible c hc (.matrix (forms.get i))
      (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩,rfl⟩)
    exact (atCellSample_correct c (.matrix (forms.get i)) compatibility hx).trans
      (correct i hi x (cs.contained c hc hx))
  · intro p hp x hx i hi
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact iff_of_false (Finset.notMem_empty i)
      (fun member => disjoint_left.mp (outside i hi) (cs.contained c hc hx) member)
/-- Extract only closures certified by the existing geometric descriptions.
A quantified closure is an uncovered obligation, not a negative label. -/
def matrixClosure? (c : ComputableCAD.Cell model n) :
    Option {g : SignFormula K n // (Prenex.matrix g).carrier model = closure c.carrier} :=
  match h : Box.fromCode model c.code with
  | none => none
  | some box => some ⟨box.describe model true, by
      simpa only [describeCellClosure,h] using describeCellClosure_correct c⟩

/-- Opportunistic batched geometry on an existing lift. The caller keeps the
quantified fallback when any source lacks a geometric closure description. -/
def fromLift? (model : RealModel K) (cells : Vector (ComputableCAD.Cell model n) k)
    (target : Prenex K n) : Option (Partition model cells target Finset.univ) := by
  let entries := fun i => matrixClosure? (cells.get i)
  if h : (List.finRange k).all (fun i => (entries i).isSome) = true then
    let selected := fun i => (entries i).get (List.all_eq_true.mp h i (List.mem_finRange i))
    let forms := Vector.ofFn fun i => (selected i).val
    exact some (geometric model cells target Finset.univ forms (fun i _ => by
      have eq : forms.get i = (selected i).val := by
        simp [forms, Vector.get]
        exact congrArg (fun j => (selected j).val) (Fin.ext rfl)
      rw [eq]
      exact (selected i).property))
  else exact none

/-- Classify the supported closures together. Materialize each optional matrix
once so that source selection and formula construction share its computation. -/
def fromMatrices? (model : RealModel K) (cells : Vector (ComputableCAD.Cell model n) k)
    (target : Prenex K n) (entry : (i : Fin k) →
      Option {g : SignFormula K n // (Prenex.matrix g).carrier model = closure (cells.get i).carrier}) :
    Option ((sources : Finset (Fin k)) × Partition model cells target sources) := by
  let entries := Vector.ofFn fun i => (entry i).map Subtype.val
  let sources := Finset.univ.filter fun i => (entries.get i).isSome
  if sources = ∅ then exact none
  else
    let forms := entries.map (·.getD (.truth false))
    refine some ⟨sources, geometric model cells target sources forms ?_⟩
    intro i hi
    have present := (Finset.mem_filter.mp hi).2
    have get : entries.get i = (entry i).map Subtype.val := by
      simp [entries, Vector.get]
      rfl
    have form : forms.get i = (entries.get i).getD (.truth false) := by
      simp [forms, Vector.get]
    rw [form, get]
    rw [get] at present
    cases h : entry i with
    | none => simp [h] at present
    | some g => exact g.property

/-- Missing sources remain available to the quantified closure solver. -/
def fromLiftPartial? (model : RealModel K) (cells : Vector (ComputableCAD.Cell model n) k)
    (target : Prenex K n) : Option ((sources : Finset (Fin k)) × Partition model cells target sources) :=
  fromMatrices? model cells target fun i => matrixClosure? (cells.get i)

end CertifiedTopology.BoundaryLabels
