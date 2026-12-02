module

public import CertifiedTopology.StraightChartCoordinates
public import CertifiedTopology.ClosedDescriptions

@[expose] public section

namespace CertifiedTopology.StraightEndpoints

open Set Filter ExecutableIsolation AlgebraicRoot CADDecision CADStacks
open scoped Topology

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

/-- An original isolating root is an exact center even when its value does not
belong to the coefficient field. -/
structure RootEndpoint (b : ComputableCAD.Cell model 1) where
  root : Root model
  reverse : Bool
  positive : ∀ t, ![StraightChart.atParam root.value reverse t] ∈ b.carrier → 0 < t
  germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ![StraightChart.atParam root.value reverse t] ∈ b.carrier

structure RootSelection (b : ComputableCAD.Cell model 1) where
  points : List (RootEndpoint b)
  covers : ∀ x ∈ closure b.carrier, x ∉ b.carrier →
    ∃ e ∈ points, x 0 = e.root.value

structure Sector (b : ComputableCAD.Cell model 1) where
  lo : Option (Root model)
  hi : Option (Root model)
  bounds : ∀ x, x ∈ b.carrier ↔ (∀ r ∈ lo, r.value < x 0) ∧ (∀ r ∈ hi, x 0 < r.value)

def sector? (b : ComputableCAD.Cell model 1) : Option (Sector b) := by
  match h : Box.fromCode model b.code with
  | none => exact none
  | some box =>
    cases box with
    | lift base slice =>
      cases base
      cases slice with
      | sectionAt _ => exact none
      | sector lo hi =>
        refine some ⟨lo,hi,fun x => ?_⟩
        change x ∈ b.code.carrier model ↔ _
        rw [← Box.fromCode_correct model b.code b.regular _ h]
        change (_ ∧ (∀ a ∈ lo.map Root.value, a < x 0) ∧
          (∀ a ∈ hi.map Root.value, x 0 < a)) ↔ _
        cases lo <;> cases hi <;> simp [Box.carrier]

theorem small {u : ℝ} (hu : 0 < u) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < u :=
  Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio u from hu) : ∀ᶠ t in 𝓝 (0 : ℝ), t < u)

def fromLower {b : ComputableCAD.Cell model 1} (s : Sector b) (r : Root model)
    (hr : r ∈ s.lo) : RootEndpoint b := by
  have lo : s.lo = some r := hr
  have bounds (x : Fin 1 → ℝ) : x ∈ b.carrier ↔
      r.value < x 0 ∧ ∀ u ∈ s.hi, x 0 < u.value := by
    simpa [lo] using s.bounds x
  have sample := (bounds b.sample.value).mp b.sample_mem
  refine ⟨r,false,?_,?_⟩
  · intro t ht
    have h : r.value < r.value + t := ((bounds _).mp ht).1
    linarith
  · filter_upwards [self_mem_nhdsWithin, small (sub_pos.mpr sample.1)] with t ht hsmall
    have ht' : 0 < t := ht
    apply (bounds _).mpr
    change r.value < r.value + t ∧ ∀ u ∈ s.hi, r.value + t < u.value
    exact ⟨lt_add_of_pos_right _ ht', fun u hu =>
      lt_trans (by linarith : r.value + t < b.sample.value 0) (sample.2 u hu)⟩

def fromUpper {b : ComputableCAD.Cell model 1} (s : Sector b) (r : Root model)
    (hr : r ∈ s.hi) : RootEndpoint b := by
  have hi : s.hi = some r := hr
  have bounds (x : Fin 1 → ℝ) : x ∈ b.carrier ↔
      (∀ l ∈ s.lo, l.value < x 0) ∧ x 0 < r.value := by
    simpa [hi] using s.bounds x
  have sample := (bounds b.sample.value).mp b.sample_mem
  refine ⟨r,true,?_,?_⟩
  · intro t ht
    have h : r.value - t < r.value := ((bounds _).mp ht).2
    linarith
  · filter_upwards [self_mem_nhdsWithin, small (sub_pos.mpr sample.2)] with t ht hsmall
    have ht' : 0 < t := ht
    apply (bounds _).mpr
    change (∀ l ∈ s.lo, l.value < r.value - t) ∧ r.value - t < r.value
    exact ⟨fun l hl => lt_trans (sample.1 l hl)
      (by linarith : b.sample.value 0 < r.value - t), sub_lt_self _ ht'⟩

/-- Compare a supplied scalar with an isolated root using its rational window
and direct evaluation in the coefficient field. -/
def checkCenter (r : Root model) (a : K) : Option (PLift (model.hom a = r.value)) := by
  match h : r.window with
  | .point q =>
    if hit : a = (q : K) then
      have inside := r.represents.inside
      rw [h] at inside
      exact some ⟨by simpa [hit] using (show r.value = (q : ℝ) from inside).symm⟩
    else exact none
  | .interval l u =>
    if hit : (l : K) < a ∧ a < (u : K) ∧ DensePolynomial.eval r.polynomial a = 0 then
      refine some ⟨r.represents.unique _ ?_ ?_⟩
      · rw [h]
        exact ⟨by simpa using model.strictMono hit.1, by simpa using model.strictMono hit.2.1⟩
      · rw [Polynomial.IsRoot.def,realPoly,Polynomial.eval_map,Polynomial.eval₂_hom,
          ← DensePolynomial.eval_correct,hit.2.2,map_zero]
    else exact none

/-- A refined CAD can describe the same endpoint by a different polynomial
and isolating window. Compare its real root exactly in that case. -/
def checkRoot (target r : Root model) : Option (PLift (target.value = r.value)) := by
  if same : target.window = r.window ∧ target.polynomial = r.polynomial then
    exact some ⟨r.represents.unique _ (same.1 ▸ target.represents.inside)
      (same.2 ▸ target.represents.root)⟩
  else
    let cmp := compareRoots model target r
    if h : cmp.val = .on then
      have eq := cmp.property.symm.trans h
      refine some ⟨?_⟩
      rcases lt_trichotomy target.value r.value with lt | e | gt
      · simp [side,lt] at eq
      · exact e
      · simp [side,gt.not_gt,gt.ne'] at eq
    else exact none

def directional? (b : ComputableCAD.Cell model 1) (reverse : Bool) :
    Option {e : RootEndpoint b // e.reverse = reverse} := do
  let s ← sector? b
  match hrev : reverse with
  | true =>
    match hu : s.hi with
    | none => none
    | some r => some ⟨fromUpper s r hu,hrev.symm⟩
  | false =>
    match hl : s.lo with
    | none => none
    | some r => some ⟨fromLower s r hl,hrev.symm⟩

def atEndpoint? (b : ComputableCAD.Cell model 1) (center : K) (reverse : Bool) :
    Option (PLift (∀ᶠ t in 𝓝[>] (0 : ℝ),
      ![StraightChart.atParam (model.hom center) reverse t] ∈ b.carrier)) := do
  let e ← directional? b reverse
  let h ← checkCenter e.val.root center
  return ⟨by simpa only [e.property, ← h.down] using e.val.germ⟩

def atRoot? (b : ComputableCAD.Cell model 1) (root : Root model) (reverse : Bool) :
    Option (PLift (∀ᶠ t in 𝓝[>] (0 : ℝ),
      ![StraightChart.atParam root.value reverse t] ∈ b.carrier)) := do
  let e ← directional? b reverse
  let h ← checkRoot root e.val.root
  return ⟨by simpa only [e.property, ← h.down] using e.val.germ⟩

/-- Splitting at the original defining polynomial exposes the target root to
one-sided counting. Each of its other roots is distinguished by the root check. -/
def splitAtRoot (root : Root model) : Multi K 1 :=
  PolynomialData.ofCoefficients root.polynomial

omit [IsStrictOrderedRing K] in
theorem splitAtRoot_zero (root : Root model) :
    Multi.evalHom model.hom ![root.value] (splitAtRoot root) = 0 := by
  change PolynomialData.evalHom model.hom root.value (PolynomialData.ofCoefficients root.polynomial) = 0
  simpa [PolynomialData.evalHom_correct,realPoly] using root.represents.root

/-- Retain scalar roots of the separate linear projection factors. Their product,
which labels the CAD code, may only isolate the same root by a wide interval. -/
def linearCenters (tests : List (Multi K 1)) : List K :=
  (tests.filterMap fun p => match (show PolynomialData K from p).coefficients with
    | [a,b] => if b = 0 then none else some (-a/b)
    | _ => none).dedup

def scalar? (r : Root model) (hints : List K) : Option {a : K // model.hom a = r.value} := by
  let sample := rootSample model r
  have value := sample.property
  cases h : sample.val with
  | rational q =>
    rw [h] at value
    exact some ⟨(q : K), by simpa [Sample.value] using value⟩
  | base a =>
    rw [h] at value
    exact some ⟨a,value⟩
  | algebraic _ =>
    exact hints.findSome? fun a => (checkCenter r a).map fun h => ⟨a,h.down⟩

def endpointsOfBound {b : ComputableCAD.Cell model 1} (bound : Option (Root model))
    (make : ∀ r ∈ bound, {e : RootEndpoint b // e.root = r}) :
    {es : List (RootEndpoint b) // ∀ r ∈ bound, ∃ e ∈ es, r = e.root} := by
  cases bound with
  | none => exact ⟨[],by simp⟩
  | some r =>
    let e := make r rfl
    exact ⟨[e.val],by simp [e.property]⟩

/-- Every finite endpoint of an open sector appears exactly on its own side,
including roots that need an algebraic field extension. -/
def selectRoots? (b : ComputableCAD.Cell model 1) : Option (RootSelection b) := do
  let s ← sector? b
  let lower := endpointsOfBound s.lo fun r hr => ⟨fromLower s r hr,rfl⟩
  let upper := endpointsOfBound s.hi fun r hr => ⟨fromUpper s r hr,rfl⟩
  return ⟨lower.val ++ upper.val,by
    intro x hx outside
    by_contra! missing
    apply outside
    apply (s.bounds x).mpr
    constructor
    · intro r hr
      have closed : closure b.carrier ⊆ {y : Fin 1 → ℝ | r.value ≤ y 0} :=
        closure_minimal (fun y hy => ((s.bounds y).mp hy).1 r hr |>.le)
          (isClosed_le continuous_const (continuous_apply 0))
      obtain ⟨e,he,equal⟩ := lower.property r hr
      exact lt_of_le_of_ne (closed hx) (fun h => missing e
        (List.mem_append_left _ he) (h.symm.trans (congrArg Root.value equal)))
    · intro r hr
      have closed : closure b.carrier ⊆ {y : Fin 1 → ℝ | y 0 ≤ r.value} :=
        closure_minimal (fun y hy => ((s.bounds y).mp hy).2 r hr |>.le)
          (isClosed_le (continuous_apply 0) continuous_const)
      obtain ⟨e,he,equal⟩ := upper.property r hr
      exact lt_of_le_of_ne (closed hx) (fun h => missing e
        (List.mem_append_right _ he) (h.trans (congrArg Root.value equal)))⟩

end CertifiedTopology.StraightEndpoints
