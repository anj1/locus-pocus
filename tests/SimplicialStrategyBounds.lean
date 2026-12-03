import CertifiedTopology.OptimalStrategy
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation

namespace QuadricStrategyBounds

open CertifiedTopology.OptimalStrategy

def locus (a b : ℝ) : Set (Fin 3 → ℝ) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = a ∧ x 2 ^ 2 = b}

private theorem axis {x : Fin 3 → ℝ} (h : x 0 ^ 2 + x 1 ^ 2 = 0) :
    x 0 = 0 ∧ x 1 = 0 := by
  have both := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  simpa using both

private theorem axis_point {x : Fin 3 → ℝ} {z : ℝ} (h : x 0 ^ 2 + x 1 ^ 2 = 0)
    (hz : x 2 = z) : x = ![0,0,z] := by
  obtain ⟨hx,hy⟩ := axis h
  funext i
  fin_cases i <;> simp_all

private theorem negative : locus (-1) 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,_⟩
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private theorem origin : locus 0 0 = {![0,0,0]} := by
  ext x
  constructor
  · rintro ⟨h,hz⟩
    exact axis_point h (by simpa using hz)
  · rintro rfl
    norm_num [locus]

private theorem poles : locus 0 1 = {![0,0,1], ![0,0,-1]} := by
  ext x
  constructor
  · rintro ⟨h,hz⟩
    have eq : (x 2 - 1) * (x 2 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp eq with pos | neg
    · exact Or.inl (axis_point h (by linarith))
    · exact Or.inr (axis_point h (by linarith))
  · rintro (rfl | hx)
    · norm_num [locus]
    · obtain rfl : x = ![0,0,-1] := hx
      norm_num [locus]

private theorem circle_size : 3 ≤ (locus 1 0).encard := by
  let u : Fin 3 → ℝ := ![1,0,0]
  let v : Fin 3 → ℝ := ![-1,0,0]
  let w : Fin 3 → ℝ := ![0,1,0]
  have diff : u ∉ ({v,w} : Set _) := by
    rintro (eq | eq)
    · have := congrFun eq 0; norm_num [u,v] at this
    · have := congrFun (show u = w from eq) 0; norm_num [u,w] at this
  have vw : v ≠ w := by
    intro eq
    have := congrFun eq 0; norm_num [v,w] at this
  have size : ({u,v,w} : Set _).encard = 3 := by
    rw [Set.encard_insert_of_notMem diff, Set.encard_pair vw]
    rfl
  rw [← size]
  apply Set.encard_le_encard
  rintro x (rfl | rfl | hx)
  · norm_num [locus,u]
  · norm_num [locus,v]
  · obtain rfl : x = w := hx
    norm_num [locus,w]

private def sample : Fin 4 → ℚ × ℚ := ![(-1,0), (0,0), (0,1), (1,0)]

private noncomputable def rank (n : ENat) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 2 else 3

private theorem ranks (i : Fin 4) : rank (locus (sample i).1 (sample i).2).encard = i.val := by
  have diff : (![0,0,1] : Fin 3 → ℝ) ≠ ![0,0,-1] := by
    intro h; have := congrFun h 2; norm_num at this
  have large := circle_size
  fin_cases i <;> norm_num [sample, rank, negative, origin, poles, Set.encard_pair diff];
    split_ifs <;> simp_all; norm_num at *

/-- Any solver whose leaves emit a fixed underlying complex and whose tests
    have three outcomes must use at least two tests in the worst case. Its
    test polynomials may have arbitrary degrees and coefficients. Even a
    bijective realization, weaker than a homeomorphism, forces the bound. -/
theorem two_observations {Q L : Type} (tree : Tree Q L) (carrier : L → Type)
    (correct : ∀ a b : ℚ, ∃ l ∈ tree.outputs, Nonempty (carrier l ≃ locus a b)) :
    2 ≤ tree.height := by
  let accepts (i : Fin 4) (l : L) := Nonempty (carrier l ≃ locus (sample i).1 (sample i).2)
  have bound := tree.distinguishable_bound accepts
    (fun i => correct (sample i).1 (sample i).2) (by
      intro i j l ⟨hi⟩ ⟨hj⟩
      apply Fin.ext
      rw [← ranks i, ← ranks j]
      exact congrArg rank (Set.encard_congr (hi.symm.trans hj)))
  by_contra! h
  have small : 3^tree.height ≤ 3^1 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The three-dimensional executable regression has an intrinsic one-query
    lower bound, regardless of which polynomial observations are available. -/
theorem squared_norm_lower {Q L : Type} (tree : Tree Q L) (carrier : L → Type)
    (correct : ∀ a : ℚ, ∃ l ∈ tree.outputs, Nonempty (carrier l ≃
      {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 ∧ a = 0})) : 1 ≤ tree.height := by
  classical
  let accepts (i : Fin 2) (l : L) := Nonempty (carrier l) ↔ i = 0
  have covers (i : Fin 2) : ∃ l ∈ tree.outputs, accepts i l := by
    obtain ⟨l,mem,⟨e⟩⟩ := correct i.val
    refine ⟨l,mem, ?_⟩
    constructor
    · rintro ⟨u⟩
      exact_mod_cast (e u).property.2
    · rintro rfl
      exact ⟨e.symm ⟨0, by norm_num⟩⟩
  have bound := tree.distinguishable_bound accepts covers (by
    intro i j l hi hj
    change (Nonempty (carrier l) ↔ i = 0) at hi
    change (Nonempty (carrier l) ↔ j = 0) at hj
    have := hi.symm.trans hj
    fin_cases i <;> fin_cases j <;> simp_all)
  by_contra! h
  have : tree.height = 0 := by omega
  simp [this] at bound

end QuadricStrategyBounds
