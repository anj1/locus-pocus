module

public import CertifiedTopology.RootSamples

@[expose] public section

namespace CertifiedTopology.AlgebraicRoot

open Set ExecutableIsolation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (model : RealModel K)

def rationalSide (a : Root model) (t : ℚ) := sign model a [-(t : K),1]

theorem rationalSide_correct (a : Root model) (t : ℚ) :
    rationalSide model a t = side a.value t := by
  simp [rationalSide,sign_correct,realPoly,DensePolynomial.polynomial,side,
    neg_add_eq_sub,sub_eq_zero]

def inWindow (a : Root model) : Window → Bool
  | .point t => rationalSide model a t == .on
  | .interval l u => rationalSide model a l == .above && rationalSide model a u == .below

private theorem sides (x y : ℝ) : (side x y = .below ↔ x < y) ∧ (side x y = .on ↔ x = y) ∧
      (side x y = .above ↔ y < x) := by
    rcases lt_trichotomy x y with lt|rfl|gt
    · simp [side,lt,lt.ne,lt.not_gt]
    · simp
    · simp [side,gt,gt.not_gt,gt.ne']

theorem inWindow_correct (a : Root model) (w : Window) :
    inWindow model a w = true ↔ a.value ∈ w.region := by
  cases w <;> simp [inWindow,rationalSide_correct,Window.region,(sides _ _).1,
    (sides _ _).2.1,(sides _ _).2.2]

/-- Cheap disjoint-window comparisons bypass algebraic arithmetic. For
    overlapping windows first detect a shared root, then refine distinct roots. -/
def compareRoots (a b : Root model) : {s : Side // s = side a.value b.value} := by
  let before (r s : Root model) := upper r.window < lower s.window
  have ltOf (r s : Root model) (h : before r s) : r.value < s.value := by
    exact ((endpoints r.represents.inside).2.trans_lt (by exact_mod_cast h : (upper r.window : ℝ) < lower s.window)).trans_le
      (endpoints s.represents.inside).1
  if h : before a b then exact ⟨.below,by simp [side, ltOf a b h]⟩
  else if h : before b a then exact ⟨.above,by simp [side,(ltOf b a h).not_gt,(ltOf b a h).ne']⟩
  else if h : inWindow model a b.window && zeroAt model a b.polynomial then
    have both := Bool.and_eq_true_iff.mp h
    have eq := b.represents.unique _ ((inWindow_correct _ _ _).mp both.1) ((zeroAt_correct _ _ _).mp both.2)
    exact ⟨.on,by simp [eq,side]⟩
  else
    have ne : a.value ≠ b.value := by
      rintro eq
      exact h (Bool.and_eq_true_iff.mpr ⟨(inWindow_correct _ _ _).mpr (eq ▸ b.represents.inside),
        (zeroAt_correct _ _ _).mpr (eq ▸ b.represents.root)⟩)
    let sep (r s : Root model) (n : ℕ) := upper (refinedWindow model r n) < lower (refinedWindow model s n)
    have ends (r s : Root model) (n : ℕ) (h : sep r s n) : r.value < s.value := by
      have hr := (endpoints (refined_contains model r n)).2
      have hs := (endpoints (refined_contains model s n)).1
      exact (hr.trans_lt (by exact_mod_cast h : (upper (refinedWindow model r n) : ℝ) < lower (refinedWindow model s n))).trans_le hs
    have existsSep : ∃ n, sep a b n ∨ sep b a n := by
      rcases lt_or_gt_of_ne ne with lt|gt
      · obtain ⟨n,h⟩ := gap_exists model a b lt
        exact ⟨n,Or.inl h⟩
      · obtain ⟨n,h⟩ := gap_exists model b a gt
        exact ⟨n,Or.inr h⟩
    let n := Nat.find existsSep
    if hs : sep a b n then exact ⟨.below,by simp [side,ends a b n hs]⟩
    else
      have lt := ends b a n ((Nat.find_spec existsSep).resolve_left hs)
      exact ⟨.above,by simp [side,lt.not_gt,lt.ne']⟩

def insertRoot (a : Root model) : List (Root model) → List (Root model)
  | [] => [a]
  | b :: bs =>
    match (compareRoots model a b).val with
    | .below => a :: b :: bs
    | .on => (if a.polynomial.length < b.polynomial.length then a else b) :: bs
    | .above => b :: insertRoot a bs

private theorem insert_mem (a : Root model) (bs : List (Root model)) (x : ℝ) :
    x ∈ (insertRoot model a bs).map Root.value ↔ x = a.value ∨ x ∈ bs.map Root.value := by
  induction bs with
  | nil => simp [insertRoot]
  | cons b bs ih =>
    have h := (compareRoots model a b).property
    rw [insertRoot]
    split <;> rename_i e
    · simp
    · rw [e] at h
      have eq : a.value = b.value := (sides _ _).2.1.mp h.symm
      split <;> simp [eq]
    · simp [ih,or_left_comm]

private theorem insert_order (a : Root model) (bs : List (Root model))
    (h : (bs.map Root.value).Pairwise (· < ·)) : ((insertRoot model a bs).map Root.value).Pairwise (· < ·) := by
  induction bs with
  | nil => simp [insertRoot]
  | cons b bs ih =>
    have hb := List.pairwise_cons.mp h
    have comp := (compareRoots model a b).property
    rw [insertRoot]
    split <;> rename_i e <;> rw [e] at comp
    · have lt : a.value < b.value := (sides _ _).1.mp comp.symm
      apply List.pairwise_cons.mpr
      exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ lt) (fun hm => lt.trans (hb.1 x hm)),h⟩
    · have eq : a.value = b.value := (sides _ _).2.1.mp comp.symm
      split <;> simpa only [List.map_cons,eq] using h
    · have lt : b.value < a.value := (sides _ _).2.2.mp comp.symm
      apply List.pairwise_cons.mpr
      exact ⟨fun x hx => ((insert_mem model a bs x).mp hx).elim (fun e => e ▸ lt) (hb.1 x),ih hb.2⟩

/-- Isolate each specialized polynomial separately and merge its exact roots.
    A nullified polynomial contributes no boundary to a stack. -/
def unionRoots : List (List K) → List (Root model)
  | [] => []
  | p :: ps => (roots model (isolate model p)).foldr (insertRoot model) (unionRoots ps)

theorem unionRoots_spec (ps : List (List K)) :
    let vs := (unionRoots model ps).map Root.value
    vs.Pairwise (· < ·) ∧ ∀ x, x ∈ vs ↔ ∃ p ∈ ps, realPoly model.hom p ≠ 0 ∧ (realPoly model.hom p).IsRoot x := by
  induction ps with
  | nil => simp [unionRoots]
  | cons p ps ih =>
    let rs := roots model (isolate model p)
    have merge (as : List (Root model)) :
        let vs := (as.foldr (insertRoot model) (unionRoots model ps)).map Root.value
        vs.Pairwise (· < ·) ∧ ∀ x, x ∈ vs ↔ x ∈ as.map Root.value ∨ x ∈ (unionRoots model ps).map Root.value := by
      induction as with
      | nil => exact ⟨ih.1,by simp⟩
      | cons a as hr =>
        exact ⟨insert_order model _ _ hr.1, fun x => by simp [insert_mem,hr.2,or_assoc]⟩
    refine ⟨(merge rs).1,fun x => ?_⟩
    change x ∈ (rs.foldr (insertRoot model) (unionRoots model ps)).map Root.value ↔ _
    rw [(merge rs).2,ih.2]
    have roots_iff : x ∈ rs.map Root.value ↔ realPoly model.hom p ≠ 0 ∧ (realPoly model.hom p).IsRoot x := by
      rw [List.mem_map]
      constructor
      · rintro ⟨r,hr,rfl⟩
        have nz : realPoly model.hom p ≠ 0 := by
          unfold rs roots at hr
          split at hr
          · contradiction
          · rename_i ws he
            have h := (isolate model p).correct
            rw [he] at h
            exact h.1
        exact ⟨nz, roots_sound model _ hr⟩
      · rintro ⟨hn,hx⟩
        exact roots_complete model _ hn hx
    rw [roots_iff]
    simp

end CertifiedTopology.AlgebraicRoot
