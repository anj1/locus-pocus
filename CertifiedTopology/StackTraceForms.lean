module

public import CertifiedTopology.StackTraceGeometry
public import CertifiedTopology.ClosedDescriptions

@[expose] public section

namespace CertifiedTopology.StackTraceForms
open Set Filter ExecutableIsolation CylindricalData CADDecision StraightStackLimits StackTraceGeometry
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K} {p : StraightSpecialization.Source K}

def lower (fences : CandidateFences.System model p) : Limit fences.roots.length → SignFormula K 1
  | .negativeInfinity => .truth true
  | .finite i => (isolatedCut model (fences.roots.get i) .below).not
  | .positiveInfinity => .truth false

def upper (fences : CandidateFences.System model p) : Limit fences.roots.length → SignFormula K 1
  | .negativeInfinity => .truth false
  | .finite i => (isolatedCut model (fences.roots.get i) .above).not
  | .positiveInfinity => .truth true

def sectionFormula (fences : CandidateFences.System model p) : Limit fences.roots.length → SignFormula K 1
  | .negativeInfinity => .truth false
  | .finite i => isolatedCut model (fences.roots.get i) .on
  | .positiveInfinity => .truth false

def sectorFormula (fences : CandidateFences.System model p) (lo hi : Limit fences.roots.length) : SignFormula K 1 :=
  (lower fences lo).and (upper fences hi)

theorem lower_correct (fences : CandidateFences.System model p) (tag : Limit fences.roots.length) (height : ℝ) :
    (lower fences tag).holds model ![height] ↔ (End.ofLimit fences tag).below height := by
  cases tag <;> simp [lower,SignFormula.holds,isolatedCut_correct,side_below,sub_neg,End.ofLimit,End.below]

theorem upper_correct (fences : CandidateFences.System model p) (tag : Limit fences.roots.length) (height : ℝ) :
    (upper fences tag).holds model ![height] ↔ (End.ofLimit fences tag).above height := by
  cases tag <;> simp [upper,SignFormula.holds,isolatedCut_correct,side_above,sub_pos,End.ofLimit,End.above]

theorem section_correct (fences : CandidateFences.System model p) (tag : Limit fences.roots.length) (height : ℝ) :
    (sectionFormula fences tag).holds model ![height] ↔
      (End.ofLimit fences tag).below height ∧ (End.ofLimit fences tag).above height := by
  cases tag with
  | negativeInfinity => simp [sectionFormula,SignFormula.holds,End.ofLimit,End.below,End.above]
  | positiveInfinity => simp [sectionFormula,SignFormula.holds,End.ofLimit,End.below,End.above]
  | finite i =>
    simp only [sectionFormula,isolatedCut_correct,side_on,Matrix.cons_val_zero,sub_eq_zero,
      End.ofLimit,End.below,End.above]
    exact ⟨fun h => h ▸ ⟨le_rfl,le_rfl⟩,fun h => le_antisymm h.2 h.1⟩

theorem sector_correct (fences : CandidateFences.System model p)
    (lo hi : Limit fences.roots.length) (height : ℝ) :
    (sectorFormula fences lo hi).holds model ![height] ↔
      (End.ofLimit fences lo).below height ∧ (End.ofLimit fences hi).above height := by
  simp only [sectorFormula,SignFormula.holds.eq_4,lower_correct,upper_correct]

/-- The slice frame is the existing lift's section/sector order. -/
def sliceFormula {m : ℕ} (fences : CandidateFences.System model p)
    (tags : Vector (Limit fences.roots.length) m) : Slice (Fin m) → SignFormula K 1
  | .sectionAt i => sectionFormula fences (tags.get i)
  | .sector lo hi => sectorFormula fences
      (lo.elim .negativeInfinity (fun i => tags.get i))
      (hi.elim .positiveInfinity (fun i => tags.get i))

noncomputable def sliceCarrier {m : ℕ} (base : Set ℝ) (roots : Fin m → ℝ → ℝ) : Slice (Fin m) → Set Space
  | .sectionAt i => sectionCarrier base (roots i)
  | .sector lo hi => sector base (lo.map roots) (hi.map roots)

/-- Full row trace correctness, using only the section limits established
by the shared count certificate and the ordered frame from lifting. -/
theorem slice_correct {m : ℕ} (fences : CandidateFences.System model p)
    (tags : Vector (Limit fences.roots.length) m) (base : Set ℝ)
    (positive : ∀ t ∈ base, 0 < t) (germ : ∀ᶠ t in Germ, t ∈ base)
    (roots : Fin m → ℝ → ℝ)
    (limits : ∀ i, (tags.get i).holds fences (roots i))
    (ordered : ∀ᶠ t in Germ, ∀ i j, i < j → roots i t < roots j t)
    (shape : Slice (Fin m)) (valid : shape ∈ CADStacks.frame m) (height : ℝ) :
    (sliceFormula fences tags shape).holds model ![height] ↔
      (0,height) ∈ closure (sliceCarrier base roots shape) := by
  cases shape with
  | sectionAt i =>
    exact (section_correct fences (tags.get i) height).trans
      (section_trace base positive germ (roots i) _ (End.ofLimit_converges fences _ _ (limits i)) height).symm
  | sector lo hi =>
    apply (sector_correct fences _ _ height).trans
    apply (sector_trace base positive germ (lo.map roots) (hi.map roots) _ _ _ _ _ height).symm
    · cases lo with
      | none => rfl
      | some i => exact End.ofLimit_converges fences _ _ (limits i)
    · cases hi with
      | none => rfl
      | some i => exact End.ofLimit_converges fences _ _ (limits i)
    · filter_upwards [ordered] with t ht f hf g hg
      obtain ⟨i,hi',rfl⟩ := Option.mem_map.mp hf
      obtain ⟨j,hj',rfl⟩ := Option.mem_map.mp hg
      have low : lo = some i := hi'
      have high : hi = some j := hj'
      have order : i < j := CADStacks.frame_ordered (by simpa only [low,high] using valid)
      exact ht i j order

def rowShape {m : ℕ} (row : Fin (2*m+1)) : Slice (Fin m) :=
  (CADStacks.frame m).get ⟨row.val,by
    simpa only [CADStacks.frame,CylindricalData.slicesOf_length,List.length_finRange] using row.isLt⟩

/-- Constant descriptions for every incoming row, all computed from the
same section rank assignment. No source-pair queries occur. -/
def rowFormula {m : ℕ} (fences : CandidateFences.System model p)
    (tags : Vector (Limit fences.roots.length) m) (row : Fin (2*m+1)) : SignFormula K 1 :=
  sliceFormula fences tags (rowShape row)

theorem row_correct {m : ℕ} (fences : CandidateFences.System model p)
    (tags : Vector (Limit fences.roots.length) m) (base : Set ℝ)
    (positive : ∀ t ∈ base, 0 < t) (germ : ∀ᶠ t in Germ, t ∈ base)
    (roots : Fin m → ℝ → ℝ)
    (limits : ∀ i, (tags.get i).holds fences (roots i))
    (ordered : ∀ᶠ t in Germ, ∀ i j, i < j → roots i t < roots j t)
    (row : Fin (2*m+1)) (height : ℝ) :
    (rowFormula fences tags row).holds model ![height] ↔
      (0,height) ∈ closure (sliceCarrier base roots (rowShape row)) :=
  slice_correct fences tags base positive germ roots limits ordered (rowShape row) (List.get_mem _ _) height
/-- The complete section assignment is executable data derived from one
fence-count vector. -/
def tagsFromCounts (fences : CandidateFences.System model p)
    (counts : Vector ℕ (fences.roots.length+1)) (sections : ℕ) :
    Vector (Limit fences.roots.length) sections := Vector.ofFn fun i => assign counts i.val

theorem tagsFromCounts_get (fences : CandidateFences.System model p)
    (counts : Vector ℕ (fences.roots.length+1)) {sections : ℕ} (i : Fin sections) :
    (tagsFromCounts fences counts sections).get i = assign counts i.val := by
  simp [tagsFromCounts,Vector.get]
  rfl

/-- A single count certificate accounts for every section and sector of
the stack. In particular no limit or desired closure predicate is assumed
as an input to this integration theorem. -/
theorem rows_fromCounts_correct {m : ℕ} (fences : CandidateFences.System model p)
    (counts : Vector ℕ (fences.roots.length+1)) (base : Set ℝ)
    (positive : ∀ t ∈ base, 0 < t) (germ : ∀ᶠ t in Germ, t ∈ base)
    (roots : Fin m → ℝ → ℝ)
    (equations : ∀ᶠ t in Germ, ∀ i, StraightSpecialization.eval model p t (roots i t) = 0)
    (sorted : ∀ᶠ t in Germ, (List.ofFn (fun i => roots i t)).Pairwise (· < ·))
    (checked : ∀ᶠ t in Germ, ∀ j, counts.get j =
      countBelow (List.ofFn (fun i => roots i t)) (fences.cuts.get j : ℝ))
    (row : Fin (2*m+1)) (height : ℝ) :
    (rowFormula fences (tagsFromCounts fences counts m) row).holds model ![height] ↔
      (0,height) ∈ closure (sliceCarrier base roots (rowShape row)) := by
  apply row_correct fences (tagsFromCounts fences counts m) base positive germ roots _ _ row height
  · intro i
    rw [tagsFromCounts_get]
    apply StraightStackLimits.assigned_limit fences counts i.val (roots i)
      (equations.mono fun t ht => ht i) (fun t => List.ofFn (fun j => roots j t)) sorted _ checked
    exact Filter.Eventually.of_forall fun t => by
      refine ⟨⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩,rfl,?_⟩
      simp [List.get_eq_getElem]
  · exact sorted.mono fun t ht => List.pairwise_ofFn.mp ht

end CertifiedTopology.StackTraceForms
