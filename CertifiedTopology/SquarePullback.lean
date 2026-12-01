module

public import CertifiedTopology.PowerGraph

@[expose] public section

namespace CertifiedTopology.SquarePullback

open Set TopologyArtifact

abbrev Space := PowerGraph.Space
abbrev Signs := Fin 3 → Bool

def signs : List Signs :=
  (List.finRange 8).map fun i k => i.val.testBit k.val

private theorem signs_nodup : signs.Nodup := by decide
private theorem mem_signs (s : Signs) : s ∈ signs :=
  (show ∀ s : Signs, s ∈ signs by decide) s

def coords : Space ≃ₜ (Fin 3 → ℝ) where
  toFun p := ![p.1.1, p.1.2, p.2]
  invFun p := ((p 0, p 1), p 2)
  left_inv _ := rfl
  right_inv p := by funext k; fin_cases k <;> rfl
  continuous_toFun := continuous_pi fun k => by fin_cases k <;> fun_prop
  continuous_invFun := by
    exact ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk (continuous_apply 2)

noncomputable def signedSqrt (a : ℝ) := √a - √(-a)
noncomputable def signedSquare (a : ℝ) := max a 0 ^ 2 - max (-a) 0 ^ 2

private theorem sqrt_pos_side {a : ℝ} (h : 0 ≤ a) : signedSqrt a = √a := by
  simp [signedSqrt, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h)]

private theorem sqrt_neg_side {a : ℝ} (h : a ≤ 0) : signedSqrt a = -√(-a) := by
  simp [signedSqrt, Real.sqrt_eq_zero_of_nonpos h]

private theorem sq_pos_side {a : ℝ} (h : 0 ≤ a) : signedSquare a = a^2 := by
  simp [signedSquare, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

private theorem sq_neg_side {a : ℝ} (h : a ≤ 0) : signedSquare a = -(a^2) := by
  simp [signedSquare, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

noncomputable def realRoot : ℝ ≃ₜ ℝ where
  toFun := signedSqrt
  invFun := signedSquare
  left_inv a := by
    rcases le_total 0 a with h | h
    · rw [sqrt_pos_side h, sq_pos_side (Real.sqrt_nonneg _), Real.sq_sqrt h]
    · rw [sqrt_neg_side h, sq_neg_side (neg_nonpos.mpr (Real.sqrt_nonneg _)), neg_sq,
        Real.sq_sqrt (neg_nonneg.mpr h), neg_neg]
  right_inv a := by
    rcases le_total 0 a with h | h
    · rw [sq_pos_side h, sqrt_pos_side (sq_nonneg a), Real.sqrt_sq h]
    · rw [sq_neg_side h, sqrt_neg_side (neg_nonpos.mpr (sq_nonneg a)), neg_neg,
        Real.sqrt_sq_eq_abs, abs_of_nonpos h, neg_neg]
  continuous_toFun := by unfold signedSqrt; fun_prop
  continuous_invFun := by unfold signedSquare; fun_prop

/-- Extend a real square-root branch on an orthant to a homeomorphism of the full
    ambient space. The extension lets the same operation transport closures. -/
noncomputable def lift (mask s : Signs) : Space ≃ₜ Space :=
  coords.trans ((Homeomorph.piCongrRight fun k =>
    if mask k then (if s k then realRoot else realRoot.trans (Homeomorph.neg ℝ))
    else Homeomorph.refl ℝ).trans coords.symm)

noncomputable def quotient (mask : Signs) (p : Space) : Space :=
  coords.symm fun k => if mask k then coords p k ^ 2 else coords p k

theorem quotient_coord (mask : Signs) (p : Space) (k : Fin 3) :
    coords (quotient mask p) k = if mask k then coords p k ^ 2 else coords p k := by
  change coords (coords.symm _) k = _
  rw [Homeomorph.apply_symm_apply]

private def admissible (mask : Signs) (q : Space) : Prop :=
  ∀ k, mask k = true → 0 ≤ coords q k

private theorem continuous_quotient (mask : Signs) : Continuous (quotient mask) := by
  apply coords.symm.continuous.comp
  apply continuous_pi
  intro k
  by_cases h : mask k = true <;> simp [h] <;> fun_prop

private theorem lift_coord (mask s : Signs) {q : Space} (hq : admissible mask q) (k : Fin 3) :
    coords (lift mask s q) k =
      if mask k then (if s k then √(coords q k) else -√(coords q k)) else coords q k := by
  change coords (coords.symm _) k = _
  rw [Homeomorph.apply_symm_apply]
  change (if mask k then (if s k then realRoot else realRoot.trans (Homeomorph.neg ℝ))
    else Homeomorph.refl ℝ) (coords q k) = _
  by_cases h : mask k = true
  · have hn := sqrt_pos_side (hq k h)
    cases s k <;> simp [h, realRoot, hn]
  · simp [h]

private theorem quotient_lift (mask s : Signs) {q : Space} (hq : admissible mask q) :
    quotient mask (lift mask s q) = q := by
  apply coords.injective
  funext k
  rw [quotient_coord, lift_coord mask s hq]
  by_cases h : mask k = true
  · have hn := Real.sq_sqrt (hq k h)
    cases s k <;> simp [h, hn]
  · simp [h]

private theorem quotient_admissible (mask : Signs) (p : Space) :
    admissible mask (quotient mask p) := by
  intro k hk
  rw [quotient_coord, ite_eq_left hk]
  positivity

private theorem lift_eq (mask s t : Signs) {q : Space} (hq : admissible mask q) :
    lift mask s q = lift mask t q ↔ ∀ k, mask k = true → s k = t k ∨ coords q k = 0 := by
  rw [← coords.injective.eq_iff, funext_iff]
  apply forall_congr'
  intro k
  rw [lift_coord mask s hq, lift_coord mask t hq]
  cases h : mask k <;> cases s k <;> cases t k <;> simp
  all_goals
    constructor
    · intro e
      have hz : √(coords q k) = 0 := by linarith
      exact (Real.sqrt_eq_zero (hq k h)).mp hz
    · intro e
      simp [e]

private theorem lift_from_point (mask : Signs) (p : Space) :
    let s : Signs := fun k => mask k && decide (0 < coords p k)
    lift mask s (quotient mask p) = p := by
  intro s
  apply coords.injective
  funext k
  rw [lift_coord mask s (quotient_admissible _ _) k, quotient_coord]
  by_cases hk : mask k = true
  · by_cases hp : 0 < coords p k
    · simp [s, hk, hp, Real.sqrt_sq hp.le]
    · simp [s, hk, hp, Real.sqrt_sq_eq_abs, abs_of_nonpos (le_of_not_gt hp)]
  · simp [hk]

def allowed (squared : Bool) (value : Side) (positive : Bool) : Bool :=
  if squared then
    match value with
    | .below => false
    | .on => !positive
    | .above => true
  else !positive

private theorem side_zero (x : ℝ) : side x 0 = .on ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [side, h, h.ne]
  · simp [h]
  · simp [side, h.not_gt, h.ne']

private theorem side_nonneg (x : ℝ) : side x 0 ≠ .below ↔ 0 ≤ x := by
  by_cases h : x < 0
  · simp [side, h, h.not_ge]
  · by_cases e : x = 0 <;> simp [side, h, e, le_of_not_gt h]

variable {C : Type}

abbrev Cell (a : Layout C) := Fin a.cells.length × Signs

/-- The input labels are signs on entire quotient cells. Only squared
    coordinates require nonnegativity or glue opposite signs at zero. -/
def layout (a : Layout C) (mask : Signs) (label : Fin a.cells.length → Fin 3 → Side) :
    Layout (Cell a) :=
  Layout.ofCells (((List.finRange a.cells.length).product signs).filter fun (i,s) =>
    (List.finRange 3).all fun k => allowed (mask k) (label i k) (s k))
    fun (i,s) (j,t) => a.incident i j &&
      (List.finRange 3).all fun k => !mask k || (s k == t k) || (label j k == .on)

noncomputable def carrier (a : Layout C) (mask : Signs) (base : C → Set Space)
    (c : Cell a) : Set Space :=
  lift mask c.2 '' base (a.cells.get c.1)

noncomputable def cellModel (a : Layout C) (mask : Signs) (base : C → Set Space)
    (c : Cell a) : carrier a mask base c ≃ₜ base (a.cells.get c.1) :=
  ((lift mask c.2).isEmbedding.homeomorphImage _).symm

private theorem mem_layout (a : Layout C) (mask : Signs)
    (label : Fin a.cells.length → Fin 3 → Side) (c : Cell a) :
    c ∈ (layout a mask label).cells ↔ ∀ k, allowed (mask k) (label c.1 k) (c.2 k) = true := by
  obtain ⟨i, s⟩ := c
  simp [layout, Layout.ofCells, List.all_eq_true, mem_signs]

theorem certified {a : Layout C} {base : C → Set Space} {S : Set Space}
    (h : Valid a base S) (mask : Signs) (label : Fin a.cells.length → Fin 3 → Side)
    (correct : ∀ i p, p ∈ base (a.cells.get i) → ∀ k, side (coords p k) 0 = label i k) :
    Valid (layout a mask label) (carrier a mask base) (quotient mask ⁻¹' S) := by
  let out := layout a mask label
  have nodup : out.cells.Nodup :=
    (List.Nodup.product (List.nodup_finRange _) signs_nodup).filter _
  have adm (c : Cell a) (hc : c ∈ out.cells) {q : Space} (hq : q ∈ base (a.cells.get c.1)) :
      admissible mask q := by
    intro k hk
    have hh := (mem_layout a mask label c).mp hc k
    rw [← correct c.1 q hq k, hk] at hh
    apply (side_nonneg _).mp
    intro he
    simp [allowed, he] at hh
  have mem (c : Cell a) (hc : c ∈ out.cells) (p : Space) :
      p ∈ carrier a mask base c ↔
        quotient mask p ∈ base (a.cells.get c.1) ∧ lift mask c.2 (quotient mask p) = p := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [quotient_lift mask c.2 (adm c hc hq)]
      exact ⟨hq, rfl⟩
    · exact fun ⟨hq, he⟩ => ⟨quotient mask p, hq, he⟩
  refine ⟨h.closed.preimage (continuous_quotient mask), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [← List.exists_mem_iff_get (l := out.cells) (p := fun c => p ∈ carrier a mask base c)]
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := (h.cover _).mp hp
      let s : Signs := fun k => mask k && decide (0 < coords p k)
      have hs : (i,s) ∈ out.cells := (mem_layout _ _ _ _).mpr fun k => by
        rw [← correct i _ hi k, quotient_coord]
        by_cases hk : mask k = true
        · rcases lt_trichotomy (coords p k) 0 with h₁ | h₁ | h₁
          · have h₂ : 0 < coords p k ^ 2 := sq_pos_of_ne_zero h₁.ne
            simp [allowed, hk, side, h₂.ne', h₂.not_gt]
          · simp [allowed, s, hk, h₁]
          · have h₂ : 0 < coords p k ^ 2 := sq_pos_of_ne_zero h₁.ne'
            simp [allowed, hk, side, h₂.ne', h₂.not_gt]
        · simp [allowed, s, hk]
      exact ⟨(i,s), hs, (mem _ hs _).mpr ⟨hi, lift_from_point mask p⟩⟩
    · rintro ⟨c, hc, hp⟩
      exact (h.cover _).mpr ⟨c.1, ((mem _ hc _).mp hp).1⟩
  · intro p i j hi hj
    let c := out.cells.get i
    let e := out.cells.get j
    have hc := List.get_mem out.cells i
    have he := List.get_mem out.cells j
    obtain ⟨hq, hs⟩ := (mem c hc p).mp hi
    obtain ⟨hr, ht⟩ := (mem e he p).mp hj
    apply nodup.injective_get
    refine Prod.ext (h.unique _ _ _ hq hr) (funext fun k => ?_)
    have sc := (mem_layout _ _ _ c).mp hc k
    have se := (mem_layout _ _ _ e).mp he k
    by_cases hk : mask k = true
    · rcases (lift_eq mask c.2 e.2 (quotient_admissible mask p)).mp (hs.trans ht.symm) k hk with hs | hz
      · exact hs
      · rw [← correct _ _ hq k, hz] at sc
        rw [← correct _ _ hr k, hz] at se
        have hc' : c.2 k = false := by simpa [allowed, hk] using sc
        have he' : e.2 k = false := by simpa [allowed, hk] using se
        exact hc'.trans he'.symm
    · have hc' : c.2 k = false := by simpa [allowed, hk] using sc
      have he' : e.2 k = false := by simpa [allowed, hk] using se
      exact hc'.trans he'.symm
  · intro i
    exact (h.nonempty _).image _
  · intro i
    exact (h.locallyClosed _).image (lift mask _).isInducing
      (lift mask _).isClosedEmbedding.isClosed_range.isLocallyClosed
  · intro i
    let c := out.cells.get i
    let := h.contractible c.1
    exact (cellModel a mask base c).contractibleSpace
  · intro i j p hp
    let c := out.cells.get i
    let e := out.cells.get j
    have hc := List.get_mem out.cells i
    have he := List.get_mem out.cells j
    obtain ⟨hq, heq⟩ := (mem e he p).mp hp
    have closed : IsClosed {q | admissible mask q} := by
      have eq : {q | admissible mask q} =
          ⋂ k : {k // mask k = true}, {q | 0 ≤ coords q k.val} := by ext q; simp [admissible]
      rw [eq]
      exact isClosed_iInter fun k => isClosed_le continuous_const ((continuous_apply k.val).comp coords.continuous)
    have admCl : closure (base (a.cells.get c.1)) ⊆ {q | admissible mask q} :=
      closure_minimal (fun _ hq => adm c hc hq) closed
    change out.incident i j = true ↔ p ∈ closure (lift mask c.2 '' base (a.cells.get c.1))
    rw [(lift mask c.2).isClosedMap.closure_image_eq_of_continuous (lift mask c.2).continuous]
    have eq : p ∈ lift mask c.2 '' closure (base (a.cells.get c.1)) ↔
        quotient mask p ∈ closure (base (a.cells.get c.1)) ∧ lift mask c.2 (quotient mask p) = p := by
      constructor
      · rintro ⟨q,hq',rfl⟩
        rw [quotient_lift mask c.2 (admCl hq')]
        exact ⟨hq', rfl⟩
      · exact fun ⟨hq',he'⟩ => ⟨quotient mask p, hq', he'⟩
    rw [eq]
    have inc : out.incident i j =
        (a.incident c.1 e.1 && (List.finRange 3).all
          fun k => !mask k || (c.2 k == e.2 k) || (label e.1 k == .on)) :=
      Layout.incident_ofCells _ _ i j
    rw [inc]
    have eq' := lift_eq mask c.2 e.2 (quotient_admissible mask p)
    rw [heq] at eq'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_finRange, true_implies, beq_iff_eq, eq', h.frontier_correct c.1 e.1 _ hq]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro k
    rw [← correct _ _ hq k, side_zero]
    cases mask k <;> simp

end CertifiedTopology.SquarePullback
