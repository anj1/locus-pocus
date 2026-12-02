module

public import CertifiedTopology.CADRootCount

@[expose] public section

namespace CertifiedTopology.StackBoundaryRanks
open ExecutableIsolation CylindricalData ComputableCAD Set
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K} {n f : ℕ}

/-- Isolate the stack source once and count all fences against the same
ordered root list. A nullified polynomial contributes zero roots. -/
def countsAt (s : ExactPoint model n) (p : Poly K n) (cuts : Vector (Multi K n) f) : Vector ℕ f :=
  let rs := AlgebraicRoot.roots s.model (isolate s.model (s.fiber p).coefficients)
  cuts.map fun cut => (rs.filter (belowCut s cut)).length

theorem countsAt_get (s : ExactPoint model n) (p : Poly K n) (cuts : Vector (Multi K n) f) (i : Fin f) :
    (countsAt s p cuts).get i = rootCountAt s p (cuts.get i) := by
  have same : (cuts.map fun cut =>
      ((AlgebraicRoot.roots s.model (isolate s.model (s.fiber p).coefficients)).filter (belowCut s cut)).length).get i =
      ((AlgebraicRoot.roots s.model (isolate s.model (s.fiber p).coefficients)).filter (belowCut s (cuts.get i))).length := by
    simp [Vector.get]
  exact same

/-- The checker checks all fence counts together. Delineability and fence
invariance are supplied by the computed base CAD cell, not assumed limits. -/
def check (b : ComputableCAD.Cell model n) (p : Poly K n) (cuts : Vector (Multi K n) f)
    (inv : ∀ i, b.Invariant (rootCountTests p (cuts.get i))) (claimed : Vector ℕ f) :
    Option {counts : Vector ℕ f // ∀ i x, x ∈ b.carrier →
      counts.get i = countBelow (sortedRoots (specialized model p x))
        (Multi.evalHom model.hom x (cuts.get i))} :=
  let expected := countsAt b.sample p cuts
  if h : claimed = expected then some ⟨claimed,fun i x hx => by
    rw [h,countsAt_get]
    exact rootCount_correct b p (cuts.get i) (inv i) x hx⟩
  else none

theorem check_produced (b : ComputableCAD.Cell model n) (p : Poly K n) (cuts : Vector (Multi K n) f)
    (inv : ∀ i, b.Invariant (rootCountTests p (cuts.get i))) :
    (check b p cuts inv (countsAt b.sample p cuts)).isSome = true := by simp [check]

/-- Consecutive count differences assign the complete contiguous range of
section ranks between fences. Zero differences retain empty candidates. -/
def rankRange (lower upper : ℕ) : List ℕ := List.range' lower (upper-lower)

theorem mem_rankRange (lo hi rank : ℕ) : rank ∈ rankRange lo hi ↔ lo ≤ rank ∧ rank < hi := by
  simp only [rankRange,List.mem_range'_1]
  by_cases h : lo ≤ hi <;> omega

/-- Exterior groups are retained as well as finite candidate groups. -/
def groups (counts : List ℕ) (total : ℕ) : List (List ℕ) :=
  ((0 :: counts).zip (counts ++ [total])).map fun pair => rankRange pair.1 pair.2

/-- Counts below a fence locate every ordered root rank simultaneously. -/
theorem rank_below_iff (rs : List ℝ) (sorted : rs.Pairwise (· < ·))
    (i : Fin rs.length) (cut : ℝ) :
    i.val < countBelow rs cut ↔ rs.get i < cut := by
  induction rs with
  | nil => exact Fin.elim0 i
  | cons a rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : a < cut
    · have count : countBelow (a :: rs) cut = countBelow rs cut + 1 := by simp [countBelow,h]
      rw [count]
      cases i using Fin.cases with
      | zero => simpa using h
      | succ i => simpa using ih tail i
    · have all : ∀ t ∈ a::rs, ¬ t < cut := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact h
        · exact fun lt => h ((head t ht).trans lt)
      have count : countBelow (a::rs) cut = 0 := by
        unfold countBelow
        rw [List.filter_eq_nil_iff.mpr (fun t ht => by simp [all t ht])]
        rfl
      rw [count]
      exact iff_of_false (Nat.not_lt_zero _) (all _ (List.get_mem _ _))
end CertifiedTopology.StackBoundaryRanks
