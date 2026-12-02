module

public import CertifiedTopology.CandidateFences
public import CertifiedTopology.StackBoundaryRanks

@[expose] public section

namespace CertifiedTopology.StraightStackLimits
open Set Filter ExecutableIsolation CylindricalData
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K} {p : StraightSpecialization.Source K}

inductive Limit (candidates : ℕ)
  | negativeInfinity
  | finite (index : Fin candidates)
  | positiveInfinity
  deriving DecidableEq, Repr

/-- Counts below consecutive fences partition every section rank. Empty
count differences retain a candidate without inventing incoming sections. -/
def assign {k : ℕ} (counts : Vector ℕ (k+1)) (rank : ℕ) : Limit k :=
  if rank < counts.get 0 then .negativeInfinity
  else match (List.finRange k).find? (fun i => decide (counts.get i.castSucc ≤ rank ∧ rank < counts.get i.succ)) with
  | some i => .finite i
  | none => .positiveInfinity

theorem assign_negative {k : ℕ} (counts : Vector ℕ (k+1)) (rank : ℕ)
    (h : assign counts rank = .negativeInfinity) : rank < counts.get 0 := by
  unfold assign at h
  split at h
  · assumption
  · split at h <;> contradiction

theorem assign_finite {k : ℕ} (counts : Vector ℕ (k+1)) (rank : ℕ) (i : Fin k)
    (h : assign counts rank = .finite i) : counts.get i.castSucc ≤ rank ∧ rank < counts.get i.succ := by
  unfold assign at h
  split at h
  · contradiction
  · split at h
    · rename_i j found
      have eq : j = i := Limit.finite.inj h
      subst j
      exact of_decide_eq_true (List.find?_some (p := fun i : Fin k => decide (counts.get i.castSucc ≤ rank ∧ rank < counts.get i.succ)) found)
    · contradiction

/-- A rank between the first and last count crosses a consecutive pair,
even without using monotonicity as a hidden certificate assumption. -/
theorem exists_count_gap {k : ℕ} (counts : Fin (k+1) → ℕ) (rank : ℕ)
    (first : counts 0 ≤ rank) (last : rank < counts (Fin.last k)) :
    ∃ i : Fin k, counts i.castSucc ≤ rank ∧ rank < counts i.succ := by
  induction k with
  | zero => exact (Nat.not_lt_of_ge first last).elim
  | succ k ih =>
    by_cases before : rank < counts (Fin.castSucc (Fin.last k))
    · obtain ⟨i,lo,hi⟩ := ih (fun j => counts j.castSucc) first before
      exact ⟨i.castSucc,by simpa using lo,by simpa only [Fin.succ_castSucc] using hi⟩
    · exact ⟨Fin.last k,Nat.le_of_not_gt before,last⟩

theorem assign_positive {k : ℕ} (counts : Vector ℕ (k+1)) (rank : ℕ)
    (h : assign counts rank = .positiveInfinity) : counts.get (Fin.last k) ≤ rank := by
  unfold assign at h
  split at h
  · contradiction
  · rename_i first
    split at h
    · contradiction
    · rename_i missing
      by_contra below
      obtain ⟨i,lo,hi⟩ := exists_count_gap (fun j => counts.get j) rank
        (Nat.le_of_not_gt first) (Nat.lt_of_not_ge below)
      have forbidden := (List.find?_eq_none.mp missing) i (List.mem_finRange i)
      exact forbidden (decide_eq_true ⟨lo,hi⟩)

noncomputable def Limit.holds (fences : CandidateFences.System model p) :
    Limit fences.roots.length → (ℝ → ℝ) → Prop
  | .negativeInfinity, z => Tendsto z (𝓝[>] 0) atBot
  | .finite i, z => Tendsto z (𝓝[>] 0) (𝓝 (fences.roots.get i).value)
  | .positiveInfinity, z => Tendsto z (𝓝[>] 0) atTop

/-- This is the simultaneous section theorem. The premises are source
root equations, current ordered ranks, and checked fence counts, rather
than the desired limits. The result covers all three kinds of rank group. -/
theorem assigned_limit (fences : CandidateFences.System model p)
    (counts : Vector ℕ (fences.roots.length+1)) (rank : ℕ) (z : ℝ → ℝ)
    (roots : ∀ᶠ t in 𝓝[>] (0 : ℝ), StraightSpecialization.eval model p t (z t) = 0)
    (stack : ℝ → List ℝ)
    (sorted : ∀ᶠ t in 𝓝[>] (0 : ℝ), (stack t).Pairwise (· < ·))
    (position : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ i : Fin (stack t).length, i.val = rank ∧ (stack t).get i = z t)
    (checked : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j,
      counts.get j = countBelow (stack t) (fences.cuts.get j : ℝ)) :
    (assign counts rank).holds fences z := by
  have parameter : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have positive : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht.ne'
  have compared : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j,
      rank < counts.get j ↔ z t < (fences.cuts.get j : ℝ) := by
    filter_upwards [sorted,position,checked] with t hs hp hc j
    obtain ⟨i,ir,iz⟩ := hp
    simpa only [ir,iz,← hc j] using StackBoundaryRanks.rank_below_iff (stack t) hs i (fences.cuts.get j : ℝ)
  cases h : assign counts rank with
  | negativeInfinity =>
    apply StraightSpecialization.escape_below model p (fun t => t) z (fences.cuts.get 0 : ℝ) parameter positive roots
    · filter_upwards [compared] with t ht
      exact ((ht 0).mp (assign_negative counts rank h)).le
    · exact fences.no_candidate_below
  | finite i =>
    have gap := assign_finite counts rank i h
    apply StraightSpecialization.bounded_root_limit model p (fun t => t) z (fences.roots.get i).value
      (fences.cuts.get i.castSucc : ℝ) (fences.cuts.get i.succ : ℝ) parameter positive roots
    · filter_upwards [compared] with t ht
      exact ⟨le_of_not_gt (fun below => (Nat.not_lt_of_ge gap.1) ((ht i.castSucc).mpr below)),
        ((ht i.succ).mp gap.2).le⟩
    · exact fences.unique_between i
  | positiveInfinity =>
    apply StraightSpecialization.escape_above model p (fun t => t) z
      (fences.cuts.get (Fin.last fences.roots.length) : ℝ) parameter positive roots
    · filter_upwards [compared] with t ht
      exact le_of_not_gt (fun below => (Nat.not_lt_of_ge (assign_positive counts rank h))
        ((ht (Fin.last fences.roots.length)).mpr below))
    · exact fences.no_candidate_above
end CertifiedTopology.StraightStackLimits
