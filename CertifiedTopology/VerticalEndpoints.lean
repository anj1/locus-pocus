module

public import CertifiedTopology.VerticalBase
public import CertifiedTopology.StraightDispatch

@[expose] public section

namespace CertifiedTopology.VerticalEndpoints
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks AlgebraicRoot
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

structure Endpoint (a : ComputableCAD.Cell model 1) {b : ComputableCAD.Cell model 2} {q : Poly K 1}
    (data : VerticalBase.Data a b q) where
  index : Fin data.fences.roots.length
  sample : AlgebraicRoot.Sample a.sample.model
  value : (a.sample.extend sample).value = ![a.sample.value 0,(data.fences.roots.get index).value]
  reverse : Bool
  fiber : SignFormula K 2
  fiber_correct : ∀ x, fiber.holds model x ↔ x = (a.sample.extend sample).value
  positive : ∀ t, Univariate.contains (mapSlice (fun i => (data.fences.roots.get i).value) data.shape)
      (StraightChart.atParam ((a.sample.extend sample).value 1) reverse t) → 0 < t
  germ : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    Univariate.contains (mapSlice (fun i => (data.fences.roots.get i).value) data.shape)
      (StraightChart.atParam ((a.sample.extend sample).value 1) reverse t)

def Endpoint.point {a : ComputableCAD.Cell model 1} {b : ComputableCAD.Cell model 2} {q : Poly K 1}
    {data : VerticalBase.Data a b q} (e : Endpoint a data) : ExactPoint model 2 := a.sample.extend e.sample

theorem Endpoint.point_value {a : ComputableCAD.Cell model 1} {b : ComputableCAD.Cell model 2} {q : Poly K 1}
    {data : VerticalBase.Data a b q} (e : Endpoint a data) :
    e.point.value = ![a.sample.value 0,(data.fences.roots.get e.index).value] := e.value

theorem equalAt_correct (a : ComputableCAD.Cell model 1) (dimension : a.code.dimension = 0)
    {b : ComputableCAD.Cell model 2} {q : Poly K 1} (data : VerticalBase.Data a b q)
    (k : Fin data.fences.roots.length) (x : Fin 2 → ℝ) (base : dropLast x ∈ a.carrier) :
    (StraightTraceDescent.equalAt q data.fences k).holds model x ↔ x 1 = (data.fences.roots.get k).value := by
  apply StraightTraceDescent.equalAt_correct model q data.fences k
  rw [VerticalBase.singleton a dimension (dropLast x) base]
  have candidate : StraightSpecialization.candidate [a.sample.fiber q] = a.sample.fiber q := by
    simp [StraightSpecialization.candidate,StraightSpecialization.normalize,data.nonzero]
  rw [candidate]
  exact (a.sample.fiber_correct q).symm

/-- Both algebraic coordinates are retained in the exact endpoint sample.
The isolating comparison is expressed over the original coefficient field. -/
def make (a : ComputableCAD.Cell model 1) (dimension : a.code.dimension = 0)
    {b : ComputableCAD.Cell model 2} {q : Poly K 1} (data : VerticalBase.Data a b q)
    (lo hi : Option (Fin data.fences.roots.length)) (shape : data.shape = .sector lo hi)
    (k : Fin data.fences.roots.length) (reverse : Bool)
    (side : if reverse then hi = some k else lo = some k) : Endpoint a data := by
  let sample := AlgebraicRoot.rootSample a.sample.model (data.fences.roots.get k)
  let point := a.sample.extend sample.val
  have value : point.value = ![a.sample.value 0,(data.fences.roots.get k).value] := by
    rw [ExactPoint.value_extend,sample.property]
    ext i
    fin_cases i <;> rfl
  let fiber := ((StraightDispatch.baseForm model a.code).rename Fin.castSucc).and
    (StraightTraceDescent.equalAt q data.fences k)
  refine ⟨k,sample.val,value,reverse,fiber,?_,?_,?_⟩
  · intro x
    change ((StraightDispatch.baseForm model a.code).rename Fin.castSucc).holds model x ∧ _ ↔ _
    rw [SignFormula.rename_correct]
    have base : (StraightDispatch.baseForm model a.code).holds model (x ∘ Fin.castSucc) ↔ dropLast x ∈ a.carrier :=
      StraightDispatch.baseForm_correct model a.code a.regular _
    rw [base]
    constructor
    · rintro ⟨hx,hy⟩
      have first := VerticalBase.singleton a dimension (dropLast x) hx
      have second := (equalAt_correct a dimension data k x hx).mp hy
      rw [value]
      ext i
      fin_cases i
      · exact congrArg (fun x : Fin 1 → ℝ => x 0) first
      · exact second
    · intro same
      have first : dropLast x = a.sample.value := by
        rw [same,value]
        ext i; fin_cases i; rfl
      have hx : dropLast x ∈ a.carrier := first.symm ▸ a.sample_mem
      refine ⟨hx,(equalAt_correct a dimension data k x hx).mpr ?_⟩
      rw [same,value]
      rfl
  · intro t ht
    rw [value,shape] at ht
    cases reverse
    · change lo = some k at side
      have lower := ht.1 (data.fences.roots.get k).value (by simp [side])
      change (data.fences.roots.get k).value < (data.fences.roots.get k).value+t at lower
      linarith
    · change hi = some k at side
      have upper := ht.2 (data.fences.roots.get k).value (by simp [side])
      change (data.fences.roots.get k).value-t < (data.fences.roots.get k).value at upper
      linarith
  · rw [value,shape]
    let lower := lo.map (data.fences.roots.get)
    let upper := hi.map (data.fences.roots.get)
    have order (i j : Fin data.fences.roots.length) (h : i < j) :
        (data.fences.roots.get i).value < (data.fences.roots.get j).value :=
      List.pairwise_iff_get.mp data.fences.ordered i j h
    have proper : ∀ i ∈ lo, ∀ j ∈ hi, i < j := by
      intro i hi' j hj'
      apply CADStacks.frame_ordered
      have low := Option.mem_some_iff.mp (show i ∈ some i from rfl)
      have eqLo : lo = some i := hi'
      have eqHi : hi = some j := hj'
      simpa only [shape,eqLo,eqHi] using data.valid
    have bounds : if reverse then
        (∀ r ∈ lower, r.value < (data.fences.roots.get k).value) ∧
        (∀ r ∈ upper, (data.fences.roots.get k).value ≤ r.value)
      else (∀ r ∈ lower, r.value ≤ (data.fences.roots.get k).value) ∧
        (∀ r ∈ upper, (data.fences.roots.get k).value < r.value) := by
      cases reverse
      · change lo = some k at side
        constructor
        · intro r hr
          obtain ⟨i,hi',rfl⟩ := Option.mem_map.mp hr
          have same : i = k := by
            have eq : lo = some i := hi'
            exact Option.some.inj (eq.symm.trans side)
          subst i
          exact le_rfl
        · intro r hr
          obtain ⟨j,hj,rfl⟩ := Option.mem_map.mp hr
          exact order k j (proper k (by rw [side]; rfl) j hj)
      · change hi = some k at side
        constructor
        · intro r hr
          obtain ⟨i,hi',rfl⟩ := Option.mem_map.mp hr
          exact order i k (proper i hi' k (by rw [side]; rfl))
        · intro r hr
          obtain ⟨j,hj,rfl⟩ := Option.mem_map.mp hr
          have same : j = k := by
            have eq : hi = some j := hj
            exact Option.some.inj (eq.symm.trans side)
          subst j
          exact le_rfl
    simpa only [lower,upper,mapSlice,Option.map_map,Function.comp_def,Matrix.cons_val_one,Matrix.cons_val_zero] using
      SliceGerm.germ_of_bounds lower upper (data.fences.roots.get k).value reverse bounds

structure Selection (a : ComputableCAD.Cell model 1) {b : ComputableCAD.Cell model 2} {q : Poly K 1}
    (data : VerticalBase.Data a b q) where
  points : List (Endpoint a data)
  covers : ∀ x ∈ closure b.carrier, x ∉ b.carrier → ∃ e ∈ points, x = e.point.value

def select (a : ComputableCAD.Cell model 1) (dimension : a.code.dimension = 0)
    {b : ComputableCAD.Cell model 2} {q : Poly K 1} (data : VerticalBase.Data a b q) :
    Option (Selection a data) := by
  match shape : data.shape with
  | .sectionAt _ => exact none
  | .sector lo hi =>
    let lower : List (Endpoint a data) := lo.toList.attach.map fun k =>
      make a dimension data lo hi shape k.val false (by simpa using k.property)
    let upper : List (Endpoint a data) := hi.toList.attach.map fun k =>
      make a dimension data lo hi shape k.val true (by simpa using k.property)
    refine some ⟨lower++upper,?_⟩
    intro point hit away
    let values (i : Fin data.fences.roots.length) := (data.fences.roots.get i).value
    let slice := mapSlice values data.shape
    have nonempty : ∃ y, Univariate.contains slice y :=
      ⟨b.sample.value 1,(data.carrier _).mp b.sample_mem |>.2⟩
    have closedEq := closedInterval_eq slice nonempty
    have closedY : IsClosed {x : Fin 2 → ℝ | x 1 ∈ closedInterval slice} := by
      rw [← closedEq]
      exact isClosed_closure.preimage (continuous_apply 1)
    have closedX : IsClosed {x : Fin 2 → ℝ | x 0 = a.sample.value 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have contains : b.carrier ⊆ {x : Fin 2 → ℝ | x 0 = a.sample.value 0} ∩
        {x : Fin 2 → ℝ | x 1 ∈ closedInterval slice} := by
      intro x hx
      have member := (data.carrier _).mp hx
      refine ⟨member.1,?_⟩
      rw [← closedEq]
      exact subset_closure member.2
    have closed := closure_minimal contains (closedX.inter closedY) hit
    have weak : (∀ k ∈ lo, values k ≤ point 1) ∧ (∀ k ∈ hi, point 1 ≤ values k) := by
      simpa [slice,shape,mapSlice,closedInterval,low,high,Option.mem_map] using closed.2
    have absent : ¬ ((∀ k ∈ lo, values k < point 1) ∧ (∀ k ∈ hi, point 1 < values k)) := by
      intro inside
      apply away
      apply (data.carrier _).mpr
      refine ⟨closed.1,?_⟩
      simpa [shape,mapSlice,Univariate.contains,Slice.Contains,Aff.eval,values,Option.mem_map] using inside
    rcases not_and_or.mp absent with bad | bad
    · push_neg at bad
      obtain ⟨k,hk,bad⟩ := bad
      have second : point 1 = values k := le_antisymm bad (weak.1 k hk)
      let endpoint := make a dimension data lo hi shape k false hk
      refine ⟨endpoint,List.mem_append_left _ ?_,?_⟩
      · have eq : lo = some k := hk
        simp [lower,eq,endpoint]
      · rw [endpoint.point_value]
        ext i
        fin_cases i
        · exact closed.1
        · simpa [endpoint,make,values] using second
    · push_neg at bad
      obtain ⟨k,hk,bad⟩ := bad
      have second : point 1 = values k := le_antisymm (weak.2 k hk) bad
      let endpoint := make a dimension data lo hi shape k true hk
      refine ⟨endpoint,List.mem_append_right _ ?_,?_⟩
      · have eq : hi = some k := hk
        simp [upper,eq,endpoint]
      · rw [endpoint.point_value]
        ext i
        fin_cases i
        · exact closed.1
        · simpa [endpoint,make,values] using second

end CertifiedTopology.VerticalEndpoints
