module

public import CertifiedTopology.StraightBoundaryLabels
public import CertifiedTopology.StraightInterior
public import CertifiedTopology.StraightChartCoordinates

@[expose] public section

namespace CertifiedTopology.CADArcGeometry
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADStacks
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

/-- An odd lift row is a continuous single-valued graph, including at
ramified branches whose derivative vanishes at a boundary endpoint. -/
theorem section_graph (a : Code K 1) (q : Poly K 1) (row : ℕ)
    (odd : row % 2 = 1) (layers : ContinuousLayers model (.lift a q row)) :
    ∃ f : a.carrier model → ℝ, Continuous f ∧
      ∀ x : Fin 2 → ℝ, x ∈ (Code.lift a q row).carrier model ↔
        ∃ hx : dropLast x ∈ a.carrier model, last x = f ⟨dropLast x,hx⟩ := by
  obtain ⟨m,s,c,carrier,dimension,continuous⟩ := layers.2
  cases s with
  | sectionAt i =>
    refine ⟨c i,continuous i,?_⟩
    intro x
    rw [carrier]
    rfl
  | sector lo hi => simp [fibreDimension,odd] at dimension

theorem section_fiber (a : Code K 1) (q : Poly K 1) (row : ℕ)
    (odd : row % 2 = 1) (layers : ContinuousLayers model (.lift a q row))
    (x : Fin 1 → ℝ) (hx : x ∈ a.carrier model) :
    ∃! y, Fin.snoc x y ∈ (Code.lift a q row).carrier model := by
  obtain ⟨f,_,graph⟩ := section_graph a q row odd layers
  have down (y : ℝ) : dropLast (Fin.snoc x y) = x := by
    ext i
    exact @Fin.snoc_castSucc 1 (fun _ => ℝ) y x i
  have carrier (y : ℝ) : Fin.snoc x y ∈ (Code.lift a q row).carrier model ↔ y = f ⟨x,hx⟩ := by
    rw [graph,down]
    simp only [last,Fin.snoc_last]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hx,h⟩⟩
  exact ⟨f ⟨x,hx⟩,(carrier _).mpr rfl,fun y hy => (carrier y).mp hy⟩

theorem section_root (a : Code K 1) (q : Poly K 1) (row : ℕ)
    (odd : row % 2 = 1) (regular : RegularCode model (.lift a q row))
    (x : Fin 2 → ℝ) (hx : x ∈ (Code.lift a q row).carrier model) :
    Multi.evalHom model.hom x (show Multi K 2 from q) = 0 := by
  have valid := regular.2 (dropLast x) hx.1
  have rank := (realStack_rank (specialized model q (dropLast x)) row (last x)).mp hx.2
  have equal : rowIndex (sortedRoots (specialized model q (dropLast x))) (last x) = row :=
    rank.resolve_left (Nat.not_le_of_lt valid.2)
  have member : last x ∈ sortedRoots (specialized model q (dropLast x)) := by
    by_contra absent
    simp only [rowIndex,absent,ite_false,add_zero] at equal
    omega
  have root := (mem_sortedRoots valid.1 _).mp member
  have zero := Polynomial.IsRoot.def.mp root
  rw [← PolynomialData.evalHom_correct] at zero
  have point : Fin.snoc (dropLast x) (last x) = x := snoc_dropLast x
  rw [← point,Multi.evalHom_snoc]
  exact zero

/-- Refining the base and keeping a graph row contained in the original
arc preserves the chosen one-sided branch. Endpoint membership of its
one-dimensional projectionEq suffices; no new closure query is needed. -/
theorem refined_germ (a : Code K 1) (q : Poly K 1) (row : ℕ)
    (odd : row % 2 = 1) (layers : ContinuousLayers model (.lift a q row))
    (c : ComputableCAD.Cell model 2) (d : ComputableCAD.Cell model 1)
    (r : Poly K 1) (j : ℕ) (code : c.code = .lift d.code r j)
    (jodd : j % 2 = 1)
    (contained : c.carrier ⊆ (Code.lift a q row).carrier model)
    (path : ℝ → Fin 2 → ℝ) (x : ℝ → Fin 1 → ℝ)
    (projectionEq : ∀ t, dropLast (path t) = x t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ (Code.lift a q row).carrier model)
    (base : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ∈ d.carrier) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ c.carrier := by
  filter_upwards [germ,base] with t ht hb
  have clayers : ContinuousLayers model (.lift d.code r j) := code ▸ c.layers
  obtain ⟨y,hy,_⟩ := section_fiber d.code r j jodd clayers (x t) hb
  have hc : Fin.snoc (x t) y ∈ c.carrier := by
    change _ ∈ c.code.carrier model
    rw [code]
    exact hy
  have ha := contained hc
  have originalBase : x t ∈ a.carrier model := (projectionEq t) ▸ ht.1
  obtain ⟨z,_,unique⟩ := section_fiber a q row odd layers (x t) originalBase
  have original : Fin.snoc (x t) (last (path t)) = path t := by
    rw [← projectionEq t]
    exact snoc_dropLast _
  have same : y = last (path t) := (unique y ha).trans (unique _ (original.symm ▸ ht)).symm
  exact original ▸ (same ▸ hc)

theorem section_getD {A : Type} (lo : Option A) (rs : List A) (i : Fin rs.length)
    (fallback : Slice A) : (slicesOf lo rs).getD (2*i.val+1) fallback = .sectionAt (rs.get i) := by
  induction rs generalizing lo with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    cases i using Fin.cases with
    | zero => simp [slicesOf]
    | succ i =>
      have index : 2*(i.val+1)+1 = (2*i.val+1)+2 := by omega
      simpa only [Fin.val_succ,index,slicesOf,List.getD_cons_succ,List.get_eq_getElem,List.getElem_cons_succ] using ih (some r) i

theorem section_position (p : Polynomial ℝ) (rank : ℕ)
    (index : Fin (sortedRoots p).length) (odd : rank = 2*index.val+1) (y : ℝ)
    (member : Univariate.contains ((realStack p).getD rank (.sector none none)) y) :
    (sortedRoots p).get index = y := by
  rw [odd,realStack,← slicesOf_real,section_getD] at member
  exact member.symm

theorem graph_from_sections (a : ComputableCAD.Cell model 1) (q : Poly K 1) {m : ℕ}
    (roots : Fin m → ℝ → ℝ)
    (stack : ∀ t, ![t] ∈ a.carrier → List.ofFn (fun i => roots i t) =
      sortedRoots (specialized model q ![t])) (i : Fin m) (point : Fin 2 → ℝ) :
    point ∈ (Code.lift a.code q (2*i.val+1)).carrier model ↔
      ![point 0] ∈ a.carrier ∧ point 1 = roots i (point 0) := by
  have down : dropLast point = ![point 0] := by ext j; fin_cases j; rfl
  change dropLast point ∈ a.carrier ∧ Univariate.contains
    ((realStack (specialized model q (dropLast point))).getD (2*i.val+1) (.sector none none)) (point 1) ↔ _
  rw [down]
  apply and_congr_right
  intro ht
  have source := stack (point 0) ht
  rw [realStack,← slicesOf_real,← source]
  let index : Fin (List.ofFn (fun j => roots j (point 0))).length :=
    ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩
  have eq : 2*i.val+1 = 2*index.val+1 := rfl
  rw [eq,section_getD]
  change point 1 = (List.ofFn (fun j => roots j (point 0))).get index ↔ _
  simp [List.get_eq_getElem,index]

/-- Ordered sections of the already lifted family, with the exact sample
union fixing their executable cardinality. -/
theorem exists_sections {n : ℕ} (b : ComputableCAD.Cell model n) (ps : List (Poly K n))
    (inv : b.Invariant (ComputableCAD.project ps)) :
    ∃ roots : Fin (StraightLiftCertificate.sectionCount b ps) → b.carrier → ℝ,
      (∀ i, Continuous (roots i)) ∧ ∀ x : b.carrier,
        List.ofFn (fun i => roots i x) = sortedRoots (specialized model (stackSource b ps) x.val) := by
  classical
  letI : PreconnectedSpace b.carrier := isPreconnected_iff_preconnectedSpace.mp b.connected
  obtain ⟨P,hP⟩ := exists_unionFamily b ps inv
  let sample : b.carrier := ⟨b.sample.value,b.sample_mem⟩
  have roots (x : b.carrier) : List.ofFn (fun i => P.rootSection sample i x) =
      sortedRoots (specialized model (stackSource b ps) x.val) := by
    apply roots_eq_sorted (stackSource_spec b ps inv x).1
      (List.pairwise_ofFn.mpr fun _ _ h => P.section_order sample x h)
    intro z
    rw [List.mem_ofFn]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ (hP x _).mp ((P.mem_roots x _).mp (P.section_mem sample x i)),
      fun ht => P.exists_section sample x ((P.mem_roots x _).mpr ((hP x z).mpr ht))⟩
  let polys := ps.dedup.map fun f => (b.sample.fiber f).coefficients
  let rs := AlgebraicRoot.unionRoots b.sample.model polys
  have hr := AlgebraicRoot.unionRoots_spec b.sample.model polys
  have source := stackSource_spec b ps inv sample
  have exactSample : rs.map AlgebraicRoot.Root.value =
      sortedRoots (specialized model (stackSource b ps) b.sample.value) := by
    apply roots_eq_sorted source.1 hr.1
    intro z
    rw [hr.2,source.2]
    simp only [polys,List.mem_map,List.mem_dedup,exists_exists_and_eq_and]
    exact exists_congr fun f => and_congr_right fun _ => by rw [b.sample.fiber_correct f]
  have size : (P.roots sample).card = StraightLiftCertificate.sectionCount b ps := by
    have eq := congrArg List.length ((roots sample).trans exactSample.symm)
    simpa only [List.length_ofFn,List.length_map,rs,polys,StraightLiftCertificate.sectionCount] using eq
  refine ⟨fun i => P.rootSection sample (Fin.cast size.symm i),fun i => P.continuous_section sample _,?_⟩
  intro x
  rw [← roots x]
  apply List.ext_getElem (by simpa only [List.length_ofFn] using size.symm)
  intro i hi hj
  simp only [List.getElem_ofFn]
  rfl

/-- A section has no new boundary over an interior point of its prefix.
All remaining boundary obligations are over finite prefix endpoints. -/
theorem closure_over_prefix (a : Code K 1) (q : Poly K 1) (j : ℕ)
    (odd : j % 2 = 1) (reg : RegularCode model (.lift a q j))
    (layers : ContinuousLayers model (.lift a q j)) (point : Fin 2 → ℝ)
    (base : dropLast point ∈ a.carrier model)
    (hit : point ∈ closure ((Code.lift a q j).carrier model)) :
    point ∈ (Code.lift a q j).carrier model := by
  have slice := (CADDecision.closure_over_base a q j reg layers point base).mp hit
  let p := specialized model q (dropLast point)
  have bound := (reg.2 (dropLast point) base).2
  rw [realStack_length] at bound
  change j < 2*(sortedRoots p).length+1 at bound
  let index : Fin (sortedRoots p).length := ⟨j/2,by omega⟩
  have row : j = 2*index.val+1 := by dsimp [index]; omega
  have shape : (realStack p).getD j (.sector none none) = .sectionAt ((sortedRoots p).get index) := by
    rw [row,realStack,← slicesOf_real,section_getD]
  change last point ∈ CADDecision.closedInterval ((realStack p).getD j (.sector none none)) at slice
  rw [shape] at slice
  change dropLast point ∈ a.carrier model ∧ Univariate.contains
    ((realStack p).getD j (.sector none none)) (last point)
  rw [shape]
  refine ⟨base,?_⟩
  change last point = (sortedRoots p).get index
  change (∀ l ∈ CADDecision.low (.sectionAt ((sortedRoots p).get index)), l ≤ last point) ∧
    (∀ u ∈ CADDecision.high (.sectionAt ((sortedRoots p).get index)), last point ≤ u) at slice
  simpa only [CADDecision.low,CADDecision.high,Option.mem_some_iff,forall_eq'] using
    le_antisymm (slice.2 _ rfl) (slice.1 _ rfl)

theorem lift_row {c : ComputableCAD.Cell model 2} (a : ComputableCAD.Cell model 1)
    (ps : List (Poly K 1)) (inv : a.Invariant (ComputableCAD.project ps))
    (member : c ∈ (ComputableCAD.lift a ps inv).cells) :
    ∃ j, j < 2*StraightLiftCertificate.sectionCount a ps+1 ∧
      c.code = .lift a.code (stackSource a ps) j := by
  change c ∈ rowCells a (stackSource a ps) (liftSamples a ps) (lift_valid a ps inv).choose at member
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  refine ⟨i.val,?_,rfl⟩
  have length := StraightLiftCertificate.lift_length a ps inv
  change (rowCells a (stackSource a ps) (liftSamples a ps) (lift_valid a ps inv).choose).length = _ at length
  simp only [rowCells,List.length_ofFn] at length
  exact length ▸ i.isLt

end CertifiedTopology.CADArcGeometry
