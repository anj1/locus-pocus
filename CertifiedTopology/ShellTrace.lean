module

public import CertifiedTopology.CADStratification

@[expose] public section

namespace CertifiedTopology.ShellTrace
open Set

abbrev Space := Fin 3 → ℝ
abbrev Base := Fin 2 → ℝ

def point (b : Base) (z : ℝ) : Space := ![b 0,b 1,z]
def fiber (b : Base) : Set Space := {x | x 0 = b 0 ∧ x 1 = b 1}
def radius (b : Base) (x : Space) : ℝ := max |x 0 - b 0| |x 1 - b 1|

/-- Retain angular endpoints: the four sides are closed parameter intervals. -/
def side (b : Base) (e theta z : ℝ) (s : Fin 4) : Space :=
  ![![b 0 + e,b 1 + theta,z], ![b 0 - e,b 1 + theta,z],
    ![b 0 + theta,b 1 + e,z], ![b 0 + theta,b 1 - e,z]] s

theorem side_radius (b : Base) (e theta z : ℝ) (he : 0 < e) (ht : |theta| ≤ e) (s : Fin 4) :
    radius b (side b e theta z s) = e := by
  fin_cases s <;> simp [side,radius,abs_of_pos he,abs_of_nonneg he.le,
    max_eq_left ht, max_eq_right ht]

theorem side_off_fiber (b : Base) (e theta z : ℝ) (he : 0 < e) (ht : |theta| ≤ e) (s : Fin 4) :
    side b e theta z s ∉ fiber b := by
  intro h
  have hz : radius b (side b e theta z s) = 0 := by
    simp only [fiber,mem_setOf_eq] at h
    simp [radius,h.1,h.2]
  rw [side_radius b e theta z he ht s] at hz
  exact he.ne' hz

theorem exists_side (b : Base) (x : Space) (off : x ∉ fiber b) :
    ∃ e > 0, ∃ theta, |theta| ≤ e ∧ ∃ s, x = side b e theta (x 2) s ∧ e = radius b x := by
  let u := x 0 - b 0
  let v := x 1 - b 1
  have positive : 0 < max |u| |v| := by
    by_contra h
    have hu : u = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans (le_of_not_gt h)) (abs_nonneg _))
    have hv : v = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans (le_of_not_gt h)) (abs_nonneg _))
    apply off
    exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp hv⟩
  refine ⟨max |u| |v|,positive,?_⟩
  by_cases major : |v| ≤ |u|
  · refine ⟨v,le_max_right _ _,?_⟩
    rw [max_eq_left major]
    by_cases sign : 0 ≤ u
    · refine ⟨0,?_,by exact (max_eq_left major).symm⟩
      ext i
      fin_cases i <;> simp [side,u,v,abs_of_nonneg sign]
    · refine ⟨1,?_,by exact (max_eq_left major).symm⟩
      ext i
      fin_cases i <;> simp [side,u,v,abs_of_neg (lt_of_not_ge sign)]
  · refine ⟨u,le_max_left _ _,?_⟩
    rw [max_eq_right (le_of_not_ge major)]
    by_cases sign : 0 ≤ v
    · refine ⟨2,?_,by exact (max_eq_right (le_of_not_ge major)).symm⟩
      ext i
      fin_cases i <;> simp [side,u,v,abs_of_nonneg sign]
    · refine ⟨3,?_,by exact (max_eq_right (le_of_not_ge major)).symm⟩
      ext i
      fin_cases i <;> simp [side,u,v,abs_of_neg (lt_of_not_ge sign)]

/-- A collar probe at ordinary height `z`, with a shell radius arbitrarily
small relative to the collar width. -/
def probe (C : Set Space) (b : Base) (z delta eta : ℝ) : Prop :=
  ∃ e > 0, e < eta ∧ ∃ theta, |theta| ≤ e ∧ ∃ h,
    |h-z| < delta ∧ ∃ s, side b e theta h s ∈ C

/-- Off-fiber closure is exactly the iterated collar/shell probe condition.
No isolated angular direction is discarded by this identity. -/
theorem off_fiber_iff (C : Set Space) (b : Base) (z : ℝ) :
    point b z ∈ closure (C \ fiber b) ↔
      ∀ delta > 0, ∀ eta > 0, probe C b z delta eta := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro near delta hd eta he
    let r := min delta eta
    have hr : 0 < r := lt_min hd he
    obtain ⟨x,⟨hc,hf⟩,hx⟩ := near r hr
    have coords := (dist_pi_lt_iff hr).mp hx
    have bound0 : |x 0-b 0| < r := by simpa [point,Real.dist_eq,abs_sub_comm] using coords 0
    have bound1 : |x 1-b 1| < r := by simpa [point,Real.dist_eq,abs_sub_comm] using coords 1
    have bound2 : |x 2-z| < r := by simpa [point,Real.dist_eq,abs_sub_comm] using coords 2
    obtain ⟨e,ep,theta,ht,s,eq,er⟩ := exists_side b x hf
    refine ⟨e,ep,?_,theta,ht,x 2,bound2.trans_le (min_le_left _ _),s,?_⟩
    · rw [er,radius]
      exact (max_lt bound0 bound1).trans_le (min_le_right _ _)
    · simpa only [← eq] using hc
  · intro probes delta hd
    obtain ⟨e,he,ed,theta,ht,h,hz,s,hc⟩ := probes delta hd delta hd
    refine ⟨side b e theta h s,⟨hc,side_off_fiber b e theta h he ht s⟩,?_⟩
    apply (dist_pi_lt_iff hd).mpr
    intro i
    have radiusBound := side_radius b e theta h he ht s
    have b0 : |side b e theta h s 0-b 0| < delta :=
      (le_max_left _ _).trans_lt (radiusBound ▸ ed)
    have b1 : |side b e theta h s 1-b 1| < delta :=
      (le_max_right _ _).trans_lt (radiusBound ▸ ed)
    have height : side b e theta h s 2 = h := by fin_cases s <;> simp [side]
    fin_cases i
    · simpa [point,Real.dist_eq,abs_sub_comm] using b0
    · simpa [point,Real.dist_eq,abs_sub_comm] using b1
    · simpa [point,Real.dist_eq,abs_sub_comm,height] using hz

/-- Angular sweeps must retain sections as well as sectors. The expected
row count is the stack's `2*m+1`, including isolated directions. -/
def checkAngularRows (roots : ℕ) (claimed : List ℕ) : Bool :=
  (claimed.all (fun row => row < 2*roots+1)) &&
    ((List.range (2*roots+1)).all (fun row => claimed.contains row))

theorem checkedAngularRows_complete (roots : ℕ) (claimed : List ℕ)
    (checked : checkAngularRows roots claimed = true) (row : ℕ) (hr : row < 2*roots+1) :
    row ∈ claimed := by
  rw [checkAngularRows, Bool.and_eq_true] at checked
  exact List.contains_iff.mp (List.all_eq_true.mp checked.2 row (List.mem_range.mpr hr))

theorem checkedAngularRows_bounded (roots : ℕ) (claimed : List ℕ)
    (checked : checkAngularRows roots claimed = true) (row : ℕ) (hr : row ∈ claimed) :
    row < 2*roots+1 := by
  rw [checkAngularRows, Bool.and_eq_true] at checked
  exact of_decide_eq_true (List.all_eq_true.mp checked.1 row hr)

/-- Central-fiber cells are added separately; shell probes alone do not
account for cells contained in the fiber. -/
theorem closure_iff (C : Set Space) (b : Base) (z : ℝ) :
    point b z ∈ closure C ↔ point b z ∈ closure (C ∩ fiber b) ∨
      ∀ delta > 0, ∀ eta > 0, probe C b z delta eta := by
  have decomposition : C = (C ∩ fiber b) ∪ (C \ fiber b) := by
    ext x; by_cases h : x ∈ fiber b <;> simp [h]
  conv_lhs => rw [decomposition, closure_union]
  exact or_congr Iff.rfl (off_fiber_iff C b z)
end CertifiedTopology.ShellTrace
