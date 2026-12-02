module

public import CertifiedTopology.ClosedDescriptions

@[expose] public section

namespace CertifiedTopology.CADDecision

open Set ExecutableIsolation CylindricalData ComputableCAD CADStacks

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

private theorem countBelow_eq_zero_iff (roots : List ℝ) (z : ℝ) :
    countBelow roots z = 0 ↔ ∀ a ∈ roots, z ≤ a := by
  simp [countBelow, List.filter_eq_nil_iff]

/-- The k-th closed sector includes its finite lower endpoint, where one
fewer root is strictly below the height. The upper endpoint has rank k. -/
private theorem closedSector_rank (roots : List ℝ) (ordered : roots.Pairwise (· < ·))
    (lo : Option ℝ) (lower : ∀ l ∈ lo, ∀ a ∈ roots, l < a) (k : ℕ)
    (bound : k ≤ roots.length) (z : ℝ) :
    z ∈ closedInterval ((slicesOf lo roots).getD (2*k) (.sector none none)) ↔
      (∀ l ∈ lo, l ≤ z) ∧ (countBelow roots z = k ∨ z ∈ roots ∧ countBelow roots z + 1 = k) := by
  induction roots generalizing lo k with
  | nil =>
    have : k = 0 := by simpa using bound
    subst k
    simp [slicesOf, closedInterval, low, high, countBelow]
  | cons a roots ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
    have first : ∀ l ∈ lo, l < a := fun l hl => lower l hl a (by simp)
    have zero : countBelow (a :: roots) z = 0 ↔ z ≤ a := by
      rw [countBelow_eq_zero_iff]
      exact ⟨fun h => h a (by simp), fun h w hw =>
        (List.mem_cons.mp hw).elim (fun e => e ▸ h) (fun hw => h.trans (head w hw).le)⟩
    cases k with
    | zero => simp [slicesOf, closedInterval, low, high, zero]
    | succ k =>
      have idx : 2*(k+1) = 2*k+2 := by omega
      have hk : k ≤ roots.length := by simpa using bound
      have recur := ih tail (some a) (by simpa using head) k hk
      rw [idx]
      change z ∈ closedInterval ((slicesOf (some a) roots).getD (2*k) (.sector none none)) ↔ _
      rw [recur]
      simp only [Option.mem_some_iff, forall_eq']
      rcases lt_trichotomy z a with before | rfl | after
      · have absent : z ∉ a :: roots := fun hz =>
          (List.mem_cons.mp hz).elim (fun e => before.ne e) (fun hz => before.asymm (head z hz))
        simp [zero.mpr before.le, absent, before.not_ge]
      · have hz := (countBelow_eq_zero_iff roots z).mpr fun w hw => (head w hw).le
        have hn : z ∉ roots := fun h => (head _ h).false
        simp [hz, zero.mpr le_rfl, hn]
        exact ⟨fun h => ⟨fun l hl => (first l hl).le, h.symm⟩, fun h => h.2.symm⟩
      · have he : countBelow (a :: roots) z = countBelow roots z + 1 := by
          simp [countBelow, after]
        have above : ∀ l ∈ lo, l ≤ z := fun l hl => ((first l hl).trans after).le
        simp [he, after.le, after.ne']
        exact fun _ => above

/-- Closed vertical fiber of a ranked row, with no quantifiers or limits. -/
def closedRow (p : Poly K n) (i : ℕ) : SignFormula K (n+1) :=
  let count k := SignFormula.rootCount (SignFormula.renamePoly p Fin.castSucc)
    (Multi.coordinate (Fin.last n)) k
  let root := rootAt p Fin.castSucc (Fin.last n)
  if i % 2 = 1 then .and root (count (i/2))
  else match i/2 with
    | 0 => count 0
    | k+1 => .or (count (k+1)) (.and root (count k))

theorem closedRow_correct (model : RealModel K) (p : Poly K n) (i : ℕ)
    (x : Fin (n+1) → ℝ) (nonzero : specialized model p (dropLast x) ≠ 0)
    (bound : i < (realStack (specialized model p (dropLast x))).length) :
    (closedRow p i).holds model x ↔
      last x ∈ closedInterval ((realStack (specialized model p (dropLast x))).getD i (.sector none none)) := by
  let f := specialized model p (dropLast x)
  let roots := sortedRoots f
  let z := last x
  have atRoot : (rootAt p Fin.castSucc (Fin.last n)).holds model x ↔ z ∈ roots :=
    (rootAt_correct model x p Fin.castSucc (Fin.last n)).trans (mem_sortedRoots nonzero z).symm
  have count (k : ℕ) :
      (SignFormula.rootCount (SignFormula.renamePoly p Fin.castSucc)
        (Multi.coordinate (Fin.last n)) k).holds model x ↔ countBelow roots z = k := by
    simp only [SignFormula.holds, SignFormula.specialized_renamePoly, Multi.eval_coordinate]
    rfl
  have stack : slicesOf none roots = realStack f := slicesOf_real _ _
  by_cases odd : i % 2 = 1
  · have hb : i < (slicesOf none roots).length := stack.symm ▸ bound
    have dim := fibreDimension_get none roots i hb
    simp [odd] at dim
    have shape : ∃ r, (realStack f).getD i (.sector none none) = .sectionAt r := by
      rw [← stack, List.getD_eq_getElem _ _ hb]
      cases e : (slicesOf none roots)[i] with
      | sectionAt r => exact ⟨r,rfl⟩
      | sector l u =>
        change fibreDimension ((slicesOf none roots)[i]) = 0 at dim
        rw [e] at dim
        contradiction
    obtain ⟨r,hr⟩ := shape
    have rank := realStack_rank f i z
    rw [or_iff_right bound.not_ge, hr] at rank
    change (z = r) ↔ rowIndex roots z = i at rank
    rw [closedRow, ite_eq_left odd, SignFormula.holds.eq_4, atRoot, count]
    change _ ↔ z ∈ closedInterval ((realStack f).getD i (.sector none none))
    rw [hr]
    have closed : z ∈ closedInterval (.sectionAt r) ↔ z = r := by
      simp only [closedInterval,mem_ofPred_eq,low,high,Option.mem_some_iff,forall_eq']
      exact ⟨fun h => le_antisymm h.2 h.1, fun e => e ▸ ⟨le_rfl,le_rfl⟩⟩
    rw [closed,rank,rowIndex]
    by_cases member : z ∈ roots <;> simp [member] <;> omega
  · have len := realStack_length f
    change (realStack f).length = 2*roots.length+1 at len
    change i < (realStack f).length at bound
    have kbound : i/2 ≤ roots.length := by omega
    have even : i = 2*(i/2) := by omega
    have sector := closedSector_rank roots (sortedRoots_order f) none (by simp) (i/2) kbound z
    rw [stack, ← even] at sector
    change _ ↔ z ∈ closedInterval ((realStack f).getD i (.sector none none))
    rw [sector, closedRow, ite_eq_right odd]
    cases k : i/2 with
    | zero => simp [count]
    | succ j => simp [SignFormula.holds.eq_5,SignFormula.holds.eq_4,atRoot,count]

end CertifiedTopology.CADDecision
