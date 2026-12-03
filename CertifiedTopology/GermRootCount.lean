module

public import CertifiedTopology.ClosedDescriptions
public import CertifiedTopology.StackBoundaryRanks
public import CertifiedTopology.CADUnionRootCount

@[expose] public section

namespace CertifiedTopology.GermRootCount
open Set Filter ExecutableIsolation CylindricalData CADDecision ComputableCAD AlgebraicRoot
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

/-- A real germ chart, rather than a forbidden embedding of infinitesimals
into the reals. The sample is ordinary; the invariant certifies its germ. -/
structure Chart (model : RealModel K) (tests : List (Multi K 1)) where
  cell : ComputableCAD.Cell model 1
  invariant : cell.Invariant tests
  germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), (![t] : Fin 1 → ℝ) ∈ cell.carrier

/-- Sign invariance of the parameter upgrades the germ chart to a wholly
positive base cell, as required by the local closure theorem. -/
theorem positive_base (c : ComputableCAD.Cell model 1)
    (inv : c.Invariant [Multi.coordinate 0]) (sample : 0 < c.sample.value 0) :
    ∀ t, ![t] ∈ c.carrier → 0 < t := by
  intro t ht
  have same := inv ![t] ht (Multi.coordinate 0) (List.mem_singleton_self _)
  rw [ComputableCAD.Cell.sign_correct] at same
  simp only [Multi.eval_coordinate,Matrix.cons_val_zero] at same
  exact side_above.mp (same.trans (side_above.mpr sample))

def zeroSample (model : RealModel K) : ExactPoint model 1 :=
  (ExactPoint.origin model).extend (.rational 0)

theorem zeroSample_value (model : RealModel K) : (zeroSample model).value = ![(0 : ℝ)] := by
  rw [zeroSample,ExactPoint.value_extend]
  ext i
  cases i using Fin.lastCases with
  | last =>
    simp only [AlgebraicRoot.Sample.value, Rat.cast_zero]
    exact @Fin.snoc_last 0 (fun _ => ℝ) 0 (ExactPoint.origin model).value
  | cast i => exact i.elim0

/-- Check an interval chart using its existing lift geometry. Angular/root
point sections are not accepted as positive parameter intervals. -/
def chart? (model : RealModel K) {tests : List (Multi K 1)}
    (c : ComputableCAD.Cell model 1) (inv : c.Invariant tests) : Option {chart : Chart model tests // chart.cell = c} := by
  match h : Box.fromCode model c.code with
  | none => exact none
  | some box =>
    cases box with
    | lift base slice =>
      cases base
      cases slice with
      | sectionAt _ => exact none
      | sector lo hi =>
        if hzero : (closedSlice model (.sector lo hi)).atSample (zeroSample model) = true then
          if hpos : 0 < c.sample.point 0 then
            refine some ⟨⟨c,inv,?_⟩,rfl⟩
            have eq := Box.fromCode_correct model c.code c.regular (.lift .origin (.sector lo hi)) h
            have sample : c.sample.value ∈ Box.carrier model (.lift .origin (.sector lo hi)) :=
              eq.symm ▸ c.sample_mem
            have positive : 0 < c.sample.value 0 := by
              simpa only [ExactPoint.value,Function.comp_apply,map_zero] using c.sample.model.strictMono hpos
            have closed := (closedSlice_correct model (.sector lo hi) (zeroSample model).value).mp
              ((SignFormula.atSample_correct _ _).mp hzero)
            rw [zeroSample_value] at closed
            change (∀ a ∈ lo.map Root.value, a ≤ 0) ∧ (∀ a ∈ hi.map Root.value, 0 ≤ a) at closed
            have upper : ∀ a ∈ hi.map Root.value, c.sample.value 0 < a := sample.2.2
            have smallReal : ∀ᶠ t in 𝓝 (0 : ℝ), t < c.sample.value 0 :=
              isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio (c.sample.value 0) from positive)
            have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c.sample.value 0 :=
              smallReal.filter_mono nhdsWithin_le_nhds
            filter_upwards [self_mem_nhdsWithin,small] with t ht hu
            change (![t] : Fin 1 → ℝ) ∈ c.code.carrier model
            rw [← eq]
            refine ⟨mem_univ _, ?_⟩
            exact ⟨fun a ha => (closed.1 a ha).trans_lt ht,
              fun a ha => hu.trans (upper a ha)⟩
          else exact none
        else exact none

/-- Scan computed cells; no closure queries or pair queries are used. -/
def choose (model : RealModel K) (tests : List (Multi K 1)) : Option (Chart model tests) :=
  let d := ComputableCAD.cad model 1 (Multi.coordinate 0 :: tests)
  d.cells.attach.findSome? fun c => (chart? model c.val
    (fun x hx q hq => d.invariant c.val c.property x hx q (List.mem_cons_of_mem _ hq))).map Subtype.val

/-- A simultaneous root-count backend along a positive straight germ.
The one-dimensional projection certifies a whole germ, including distinct
roots such as ε and 2ε which have the same ordinary residue. -/
def counts (model : RealModel K) (p : Poly K 1) {f : ℕ} (cuts : Vector (Multi K 1) f) :
    Option {values : Vector ℕ f // ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      values.get i = countBelow (sortedRoots (specialized model p ![t]))
        (Multi.evalHom model.hom ![t] (cuts.get i))} := by
  let tests := cuts.toList.flatMap (rootCountTests p)
  match choose model tests with
  | none => exact none
  | some chart =>
    let values := StackBoundaryRanks.countsAt chart.cell.sample p cuts
    refine some ⟨values,?_⟩
    filter_upwards [chart.germ] with t ht i
    rw [StackBoundaryRanks.countsAt_get]
    apply rootCount_correct chart.cell p (cuts.get i) _ _ ht
    intro x hx q hq
    apply chart.invariant x hx q
    exact List.mem_flatMap.mpr ⟨cuts.get i,by simp [Vector.get],hq⟩
/-- The stack version consumes the separate source polynomials retained by
lifting. It never constructs a squarefree program for their expanded product. -/
def countsSources (model : RealModel K) (ps : List (Poly K 1)) {f : ℕ} (cuts : Vector (Multi K 1) f) :
    Option {values : Vector ℕ f // ∃ chart : Chart model
      (ComputableCAD.project ps ++ cuts.toList.flatMap (fun cut => ps.map (fun p => evalAtCut p cut))),
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
        values.get i = countBelow (sortedRoots (specialized model (stackSource chart.cell ps) ![t]))
          (Multi.evalHom model.hom ![t] (cuts.get i))} := by
  let tests := ComputableCAD.project ps ++ cuts.toList.flatMap (fun cut => ps.map (fun p => evalAtCut p cut))
  match choose model tests with
  | none => exact none
  | some chart =>
    have inv : chart.cell.Invariant (ComputableCAD.project ps) := fun x hx q hq =>
      chart.invariant x hx q (List.mem_append_left _ hq)
    have fences (i : Fin f) (p : Poly K 1) (hp : p ∈ ps) :
        chart.cell.Invariant [evalAtCut p (cuts.get i)] := by
      intro x hx q hq
      obtain rfl := List.mem_singleton.mp hq
      apply chart.invariant x hx
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨cuts.get i,by simp [Vector.get],List.mem_map.mpr ⟨p,hp,rfl⟩⟩)
    let values := unionCountsAt chart.cell.sample ps cuts
    refine some ⟨values,chart,?_⟩
    filter_upwards [chart.germ] with t ht i
    rw [unionCountsAt_correct chart.cell ps cuts inv i]
    exact union_rootCount_uniform chart.cell ps (cuts.get i) inv (fences i) ![t] ht

/-- Post-lift producer: reuse the existing base's source-projection proof.
Only the boundary-fence tests and base description are decomposed again;
the full source projection is proof data and is not recomputed at runtime. -/
def countsOnGerm {n : ℕ} (onGerm : ComputableCAD.Cell model n → Prop) (splitAt : Multi K n)
    (recognize : (c : ComputableCAD.Cell model n) →
      Option (PLift (onGerm c)))
    (b : ComputableCAD.Cell model n) (ps : List (Poly K n))
    (invariant : b.Invariant (ComputableCAD.project ps)) {f : ℕ}
    (cuts : Vector (Multi K n) f) :
    Option {values : Vector ℕ f // ∃ c : ComputableCAD.Cell model n,
      c.carrier ⊆ b.carrier ∧ onGerm c ∧
      ∀ i x, x ∈ c.carrier → values.get i =
        countBelow (sortedRoots (specialized model (stackSource b ps) x))
          (Multi.evalHom model.hom x (cuts.get i))} := by
  let plan := (describeCell b).compile model
  let fences := cuts.toList.flatMap (fun cut => ps.map (fun p => evalAtCut p cut))
  let d := ComputableCAD.cad model n (splitAt :: (plan.tests ++ fences))
  let invPlan (c : {c // c ∈ d.cells}) : c.val.Invariant plan.tests :=
    fun x hx q hq => d.invariant c.val c.property x hx q
      (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
  let attempt (c : {c // c ∈ d.cells}) :=
    if hit : plan.evaluate c.val (invPlan c) = true then
      have contained : c.val.carrier ⊆ b.carrier := by
        intro x hx
        rw [← describeCell_correct b]
        exact (plan.correct c.val (invPlan c) x hx).mp hit
      have inv : c.val.Invariant (ComputableCAD.project ps) := by
        intro x hx q hq
        rw [ComputableCAD.Cell.sign_correct]
        exact (invariant x (contained hx) q hq).trans
          (invariant c.val.sample.value (contained c.val.sample_mem) q hq).symm
      have fence (i : Fin f) (p : Poly K n) (hp : p ∈ ps) :
          c.val.Invariant [evalAtCut p (cuts.get i)] := by
        intro x hx q hq
        obtain rfl := List.mem_singleton.mp hq
        apply d.invariant c.val c.property x hx
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨cuts.get i,by simp [Vector.get],List.mem_map.mpr ⟨p,hp,rfl⟩⟩))
      match recognize c.val with
      | none => none
      | some chart =>
        let values := unionCountsAt c.val.sample ps cuts
        some (⟨values,c.val,contained,chart.down,fun i x hx => by
          rw [unionCountsAt_correct c.val ps cuts inv i,
            stackSource_roots_eq b c.val ps invariant inv x (contained hx) hx]
          exact union_rootCount_uniform c.val ps (cuts.get i) inv (fence i) x hx⟩ :
          {values : Vector ℕ f // ∃ cell : ComputableCAD.Cell model n,
            cell.carrier ⊆ b.carrier ∧ onGerm cell ∧
              ∀ i x, x ∈ cell.carrier → values.get i =
                countBelow (sortedRoots (specialized model (stackSource b ps) x))
                  (Multi.evalHom model.hom x (cuts.get i))})
    else none
  exact d.cells.attach.findSome? attempt

/-- Positive-at-zero specialization of the chart-independent counting pass. -/
def countsLifted (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (invariant : b.Invariant (ComputableCAD.project ps)) {f : ℕ}
    (cuts : Vector (Multi K 1) f) :=
  countsOnGerm (model := model) (fun c => ∀ᶠ t in 𝓝[>] (0 : ℝ), ![t] ∈ c.carrier)
    (Multi.coordinate 0) (fun c =>
    let inv : c.Invariant [] := fun _ _ _ h => (List.not_mem_nil h).elim
    (chart? model c inv).map fun chart =>
      ⟨by simpa only [chart.property] using chart.val.germ⟩) b ps invariant cuts

end CertifiedTopology.GermRootCount
