module

public import CertifiedTopology.StraightStackLimits

@[expose] public section

namespace CertifiedTopology.StackTraceGeometry
open Set Filter
open scoped Topology

abbrev Germ := 𝓝[>] (0 : ℝ)
abbrev Space := ℝ × ℝ

/-- Extended heights are interpreted only in proofs; the executable stack
certificate uses candidate indices and the two infinity constructors. -/
inductive End
  | bottom
  | finite (height : ℝ)
  | top

noncomputable def End.converges : End → (ℝ → ℝ) → Prop
  | .bottom, f => Tendsto f Germ atBot
  | .finite h, f => Tendsto f Germ (𝓝 h)
  | .top, f => Tendsto f Germ atTop

def End.below (height : ℝ) : End → Prop
  | .bottom => True
  | .finite h => h ≤ height
  | .top => False

def End.above (height : ℝ) : End → Prop
  | .bottom => False
  | .finite h => height ≤ h
  | .top => True

/-- Pull a boundary approach into a positive parameter germ. -/
theorem approach {S : Set Space} {height : ℝ} (hit : (0,height) ∈ closure S)
    (positive : ∀ x ∈ S, 0 < x.1) :
    ∃ F : Filter Space, F.NeBot ∧ Tendsto Prod.fst F Germ ∧
      Tendsto Prod.snd F (𝓝 height) ∧ ∀ᶠ x in F, x ∈ S := by
  let F := 𝓝[S] (0,height)
  have nontrivial : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hit
  have members : ∀ᶠ x in F, x ∈ S := self_mem_nhdsWithin
  have parameter : Tendsto Prod.fst F (𝓝 (0 : ℝ)) :=
    (continuous_fst.tendsto (0,height)).mono_left nhdsWithin_le_nhds
  refine ⟨F,nontrivial,tendsto_nhdsWithin_iff.mpr ⟨parameter,?_⟩,
    (continuous_snd.tendsto (0,height)).mono_left nhdsWithin_le_nhds,members⟩
  filter_upwards [members] with x hx
  exact positive x hx

theorem End.lower_bound {A : Type} {F : Filter A} [F.NeBot]
    (bound : ℝ → ℝ) (parameter value : A → ℝ) (limitEnd : End) (height : ℝ)
    (limit : limitEnd.converges bound) (hp : Tendsto parameter F Germ)
    (hv : Tendsto value F (𝓝 height)) (below : ∀ᶠ x in F, bound (parameter x) ≤ value x) :
    limitEnd.below height := by
  cases limitEnd with
  | bottom => trivial
  | finite h => exact le_of_tendsto_of_tendsto (limit.comp hp) hv below
  | top =>
    have lower : ∀ᶠ x in F, height+2 ≤ bound (parameter x) := (tendsto_atTop.mp (limit.comp hp)) _
    have upper : ∀ᶠ x in F, value x < height+1 :=
      hv.eventually (isOpen_Iio.mem_nhds (show height < height+1 by linarith))
    have impossible : ∀ᶠ x in F, False := by
      filter_upwards [lower,upper,below] with x hl hu hb
      linarith
    exact (Filter.Eventually.exists impossible).choose_spec

theorem End.upper_bound {A : Type} {F : Filter A} [F.NeBot]
    (bound : ℝ → ℝ) (parameter value : A → ℝ) (limitEnd : End) (height : ℝ)
    (limit : limitEnd.converges bound) (hp : Tendsto parameter F Germ)
    (hv : Tendsto value F (𝓝 height)) (above : ∀ᶠ x in F, value x ≤ bound (parameter x)) :
    limitEnd.above height := by
  cases limitEnd with
  | top => trivial
  | finite h => exact le_of_tendsto_of_tendsto hv (limit.comp hp) above
  | bottom =>
    have upper : ∀ᶠ x in F, bound (parameter x) ≤ height-2 := (tendsto_atBot.mp (limit.comp hp)) _
    have lower : ∀ᶠ x in F, height-1 < value x :=
      hv.eventually (isOpen_Ioi.mem_nhds (show height-1 < height by linarith))
    have impossible : ∀ᶠ x in F, False := by
      filter_upwards [lower,upper,above] with x hl hu hb
      linarith
    exact (Filter.Eventually.exists impossible).choose_spec

/-- A uniformly interior selection converges to every point between the
limiting bounds, including either endpoint and a coalesced singleton. -/
theorem interior_selection (lo hi : ℝ → ℝ) (lower upper height : ℝ)
    (hl : Tendsto lo Germ (𝓝 lower)) (hu : Tendsto hi Germ (𝓝 upper))
    (bounds : lower ≤ height ∧ height ≤ upper) (ordered : ∀ᶠ t in Germ, lo t < hi t) :
    ∃ value : ℝ → ℝ, Tendsto value Germ (𝓝 height) ∧
      ∀ᶠ t in Germ, lo t < value t ∧ value t < hi t := by
  let clamp := fun t => max (lo t) (min height (hi t))
  let middle := fun t => (lo t+hi t)/2
  let value := fun t => (1-t)*clamp t + t*middle t
  have parameter : Tendsto (fun t : ℝ => t) Germ (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have constantHeight : Tendsto (fun _ : ℝ => height) Germ (𝓝 height) := tendsto_const_nhds
  have constantOne : Tendsto (fun _ : ℝ => (1 : ℝ)) Germ (𝓝 1) := tendsto_const_nhds
  have clampLimit : Tendsto clamp Germ (𝓝 height) := by
    simpa only [clamp,min_eq_left bounds.2,max_eq_right bounds.1] using
      hl.max (constantHeight.min hu)
  have middleLimit : Tendsto middle Germ (𝓝 ((lower+upper)/2)) := (hl.add hu).div_const 2
  have valueLimit : Tendsto value Germ (𝓝 height) := by
    simpa only [value,sub_zero,one_mul,zero_mul,add_zero] using
      ((constantOne.sub parameter).mul clampLimit).add (parameter.mul middleLimit)
  refine ⟨value,valueLimit,?_⟩
  have small : ∀ᶠ t in Germ, t < 1 :=
    (show ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 from isOpen_Iio.mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,small,ordered] with t ht hs ho
  have low : lo t ≤ clamp t := le_max_left _ _
  have high : clamp t ≤ hi t := max_le ho.le (min_le_right _ _)
  have midLow : 0 < middle t-lo t := by dsimp [middle]; linarith
  have midHigh : 0 < hi t-middle t := by dsimp [middle]; linarith
  have firstLow := mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr low)
  have firstHigh := mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr high)
  have strictLow := mul_pos ht midLow
  have strictHigh := mul_pos ht midHigh
  dsimp only [value]
  constructor <;> nlinarith

/-- Clipping unbounded lower sections preserves the finite heights of
interest and supplies bounded curves for the interior-selection theorem. -/
theorem End.lower_clip (limitEnd : End) (f : ℝ → ℝ) (height : ℝ)
    (limit : limitEnd.converges f) (allowed : limitEnd.below height) :
    ∃ lower ≤ height, Tendsto (fun t => max (f t) (height-1)) Germ (𝓝 lower) := by
  cases limitEnd with
  | top => exact allowed.elim
  | finite h =>
    exact ⟨max h (height-1),max_le allowed (by linarith),limit.max tendsto_const_nhds⟩
  | bottom =>
    refine ⟨height-1,by linarith,?_⟩
    have bounded := (tendsto_atBot.mp limit) (height-1)
    have eq : (fun t => max (f t) (height-1)) =ᶠ[Germ] (fun _ => height-1) :=
      bounded.mono fun t ht => max_eq_right ht
    exact (tendsto_congr' eq).mpr tendsto_const_nhds

theorem End.upper_clip (limitEnd : End) (f : ℝ → ℝ) (height : ℝ)
    (limit : limitEnd.converges f) (allowed : limitEnd.above height) :
    ∃ upper, height ≤ upper ∧ Tendsto (fun t => min (f t) (height+1)) Germ (𝓝 upper) := by
  cases limitEnd with
  | bottom => exact allowed.elim
  | finite h =>
    exact ⟨min h (height+1),le_min allowed (by linarith),limit.min tendsto_const_nhds⟩
  | top =>
    refine ⟨height+1,by linarith,?_⟩
    have bounded := (tendsto_atTop.mp limit) (height+1)
    have eq : (fun t => min (f t) (height+1)) =ᶠ[Germ] (fun _ => height+1) :=
      bounded.mono fun t ht => min_eq_right ht
    exact (tendsto_congr' eq).mpr tendsto_const_nhds

noncomputable def End.ofLimit {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {model : ExecutableIsolation.RealModel K} {p : StraightSpecialization.Source K}
    (fences : CandidateFences.System model p) : StraightStackLimits.Limit fences.roots.length → End
  | .negativeInfinity => .bottom
  | .finite i => .finite (fences.roots.get i).value
  | .positiveInfinity => .top

theorem End.ofLimit_converges {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {model : ExecutableIsolation.RealModel K} {p : StraightSpecialization.Source K}
    (fences : CandidateFences.System model p) (tag : StraightStackLimits.Limit fences.roots.length)
    (f : ℝ → ℝ) (limit : tag.holds fences f) : (End.ofLimit fences tag).converges f := by
  cases tag <;> exact limit

def sectionCarrier (base : Set ℝ) (f : ℝ → ℝ) : Set Space := {x | x.1 ∈ base ∧ x.2 = f x.1}

/-- Section traces are singleton finite limits, or empty for an escaping
section. This theorem uses the same extended-height interface as sectors. -/
theorem section_trace (base : Set ℝ) (positive : ∀ t ∈ base, 0 < t)
    (germ : ∀ᶠ t in Germ, t ∈ base) (f : ℝ → ℝ) (limitEnd : End)
    (limit : limitEnd.converges f) (height : ℝ) :
    (0,height) ∈ closure (sectionCarrier base f) ↔ limitEnd.below height ∧ limitEnd.above height := by
  constructor
  · intro hit
    obtain ⟨F,hn,hp,hv,members⟩ := approach hit (fun x hx => positive _ hx.1)
    letI := hn
    exact ⟨End.lower_bound f Prod.fst Prod.snd limitEnd height limit hp hv
        (members.mono fun x hx => hx.2.symm.le),
      End.upper_bound f Prod.fst Prod.snd limitEnd height limit hp hv
        (members.mono fun x hx => hx.2.le)⟩
  · rintro ⟨lower,upper⟩
    cases limitEnd with
    | bottom => exact upper.elim
    | top => exact lower.elim
    | finite h =>
      have same : height = h := le_antisymm upper lower
      subst height
      have parameter : Tendsto (fun t : ℝ => t) Germ (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      apply mem_closure_of_tendsto (parameter.prodMk_nhds limit)
      exact germ.mono fun t ht => ⟨ht,rfl⟩

/-- Missing bounds denote the outer, unbounded sectors. -/
def sector (base : Set ℝ) (lo hi : Option (ℝ → ℝ)) : Set Space :=
  {x | x.1 ∈ base ∧ (∀ f ∈ lo, f x.1 < x.2) ∧ ∀ f ∈ hi, x.2 < f x.1}

/-- Limits of the bounding sections determine the whole sector trace;
coalescing sections and escaping sections require no extra cases from an
input planner. -/
theorem sector_trace (base : Set ℝ) (positive : ∀ t ∈ base, 0 < t)
    (germ : ∀ᶠ t in Germ, t ∈ base) (lo hi : Option (ℝ → ℝ)) (lower upper : End)
    (hl : match lo with | none => lower = .bottom | some f => lower.converges f)
    (hu : match hi with | none => upper = .top | some f => upper.converges f)
    (ordered : ∀ᶠ t in Germ, ∀ f ∈ lo, ∀ g ∈ hi, f t < g t) (height : ℝ) :
    (0,height) ∈ closure (sector base lo hi) ↔ lower.below height ∧ upper.above height := by
  constructor
  · intro hit
    obtain ⟨F,hn,hp,hv,members⟩ := approach hit (fun x hx => positive _ hx.1)
    letI := hn
    constructor
    · cases lo with
      | none => simpa only [hl,End.below]
      | some f =>
        apply End.lower_bound f Prod.fst Prod.snd lower height hl hp hv
        exact members.mono fun x hx => (hx.2.1 f rfl).le
    · cases hi with
      | none => simpa only [hu,End.above]
      | some f =>
        apply End.upper_bound f Prod.fst Prod.snd upper height hu hp hv
        exact members.mono fun x hx => (hx.2.2 f rfl).le
  · rintro ⟨lowerAllowed,upperAllowed⟩
    let clippedLo := fun t => lo.elim (height-1) (fun f => max (f t) (height-1))
    let clippedHi := fun t => hi.elim (height+1) (fun f => min (f t) (height+1))
    have lowerLimit : ∃ l ≤ height, Tendsto clippedLo Germ (𝓝 l) := by
      cases lo with
      | none => exact ⟨height-1,by linarith,tendsto_const_nhds⟩
      | some f => exact End.lower_clip lower f height hl lowerAllowed
    have upperLimit : ∃ u, height ≤ u ∧ Tendsto clippedHi Germ (𝓝 u) := by
      cases hi with
      | none => exact ⟨height+1,by linarith,tendsto_const_nhds⟩
      | some f => exact End.upper_clip upper f height hu upperAllowed
    obtain ⟨l,lh,limitLo⟩ := lowerLimit
    obtain ⟨u,hu',limitHi⟩ := upperLimit
    have lowSmall : ∀ᶠ t in Germ, clippedLo t < height+1 :=
      limitLo.eventually (isOpen_Iio.mem_nhds (show l < height+1 by linarith))
    have highLarge : ∀ᶠ t in Germ, height-1 < clippedHi t :=
      limitHi.eventually (isOpen_Ioi.mem_nhds (show height-1 < u by linarith))
    have clippedOrder : ∀ᶠ t in Germ, clippedLo t < clippedHi t := by
      filter_upwards [ordered,lowSmall,highLarge] with t ho hs hl'
      cases lo with
      | none => exact hl'
      | some f =>
        cases hi with
        | none => exact hs
        | some g =>
          apply max_lt
          · exact lt_min (ho f rfl g rfl) ((le_max_left _ _).trans_lt hs)
          · exact lt_min (hl'.trans_le (min_le_left _ _)) (by linarith)
    obtain ⟨value,limitValue,inside⟩ := interior_selection clippedLo clippedHi l u height limitLo limitHi ⟨lh,hu'⟩ clippedOrder
    have parameter : Tendsto (fun t : ℝ => t) Germ (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    apply mem_closure_of_tendsto (parameter.prodMk_nhds limitValue)
    filter_upwards [germ,inside] with t ht hv
    refine ⟨ht,?_,?_⟩
    · intro f hf
      cases lo with
      | none => cases hf
      | some g =>
        obtain rfl := Option.mem_some_iff.mp hf
        exact (le_max_left _ _).trans_lt hv.1
    · intro f hf
      cases hi with
      | none => cases hf
      | some g =>
        obtain rfl := Option.mem_some_iff.mp hf
        exact hv.2.trans_le (min_le_left _ _)
end CertifiedTopology.StackTraceGeometry
