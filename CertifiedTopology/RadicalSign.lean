module

public import CertifiedTopology.PowerGraph

@[expose] public section

namespace CertifiedTopology.RadicalSign

def negate : Side → Side
  | .below => .above
  | .on => .on
  | .above => .below

def multiply : Side → Side → Side
  | .below, y => negate y
  | .on, _ => .on
  | .above, y => y

def add (x y difference : Side) : Side :=
  match x, y with
  | .on, y => y
  | x, .on => x
  | .below, .below => .below
  | .above, .above => .above
  | .above, .below => difference
  | .below, .above => negate difference

def root (upper : Bool) (d : Side) : Side :=
  if d == .above then (if upper then .above else .below) else .on

def classify (upper : Bool) (d a b difference : Side) : Side :=
  add a (multiply b (root upper d)) difference

private theorem below {x : ℝ} (h : x < 0) : side x 0 = .below := by simp [side, h]
private theorem above {x : ℝ} (h : 0 < x) : side x 0 = .above := by simp [side, h.not_gt, h.ne']

private theorem mul_correct (x y : ℝ) :
    side (x*y) 0 = multiply (side x 0) (side y 0) := by
  rcases lt_trichotomy x 0 with x₀ | rfl | x₀
  · rcases lt_trichotomy y 0 with y₀ | rfl | y₀
    · rw [below x₀, below y₀, above (mul_pos_of_neg_of_neg x₀ y₀)]
      rfl
    · simp [below x₀, multiply, negate]
    · rw [below x₀, above y₀, below (mul_neg_of_neg_of_pos x₀ y₀)]
      rfl
  · simp [multiply]
  · rcases lt_trichotomy y 0 with y₀ | rfl | y₀
    · rw [above x₀, below y₀, below (mul_neg_of_pos_of_neg x₀ y₀)]
      rfl
    · simp [above x₀, multiply]
    · rw [above x₀, above y₀, above (mul_pos x₀ y₀)]
      rfl

private theorem add_correct (x y : ℝ) :
    side (x+y) 0 = add (side x 0) (side y 0) (side (x^2-y^2) 0) := by
  have fact : side (x^2-y^2) 0 = multiply (side (x-y) 0) (side (x+y) 0) := by
    rw [show x^2-y^2 = (x-y)*(x+y) by ring, mul_correct]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [below hx, below hy, below (add_neg hx hy)]
      rfl
    · simp [add, below hx]
    · rw [below hx, above hy, fact, below (sub_neg.mpr (hx.trans hy))]
      cases side (x+y) 0 <;> rfl
  · simp [add]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [above hx, below hy, fact, above (sub_pos.mpr (hy.trans hx))]
      rfl
    · simp [add, above hx]
    · rw [above hx, above hy, above (add_pos hx hy)]
      rfl

theorem classify_correct (upper : Bool) {d : ℝ} (hd : 0 ≤ d) (a b : ℝ) :
    side (a + b * (if upper then √d else -√d)) 0 =
      classify upper (side d 0) (side a 0) (side b 0) (side (a^2-b^2*d) 0) := by
  have sq : (if upper then √d else -√d)^2 = d := by
    cases upper <;> simp [Real.sq_sqrt hd]
  have sign : side (if upper then √d else -√d) 0 = root upper (side d 0) := by
    rcases hd.eq_or_lt with he | hp
    · simp [← he, root]
    · cases upper
      · simp [root, above hp, below (neg_neg_of_pos (Real.sqrt_pos.mpr hp))]
      · simp [root, above hp, above (Real.sqrt_pos.mpr hp)]
  rw [add_correct, mul_correct, sign, mul_pow, sq]
  rfl

end CertifiedTopology.RadicalSign
