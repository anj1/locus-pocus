module

public import CertifiedTopology.StraightSpecialization
public import CertifiedTopology.RootSamples

@[expose] public section

namespace CertifiedTopology.CandidateFences
open ExecutableIsolation AlgebraicRoot Set
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

/-- Rational fences come from root windows and exact separation, rather than
from a radius whose adequacy is guessed numerically. -/
def gap (model : RealModel K) (lo hi : Option (Root model))
    (ordered : ∀ a ∈ lo, ∀ b ∈ hi, a.value < b.value) :
    {q : ℚ // (∀ a ∈ lo, a.value < (q : ℝ)) ∧ (∀ b ∈ hi, (q : ℝ) < b.value)} := by
  cases lo with
  | none =>
    cases hi with
    | none => exact ⟨0,by simp,by simp⟩
    | some b =>
      refine ⟨lower b.window - 1,by simp,?_⟩
      intro r hr
      obtain rfl := Option.mem_some_iff.mp hr
      have bound := (endpoints b.represents.inside).1
      push_cast
      linarith
  | some a =>
    cases hi with
    | none =>
      refine ⟨upper a.window + 1,?_,by simp⟩
      intro r hr
      obtain rfl := Option.mem_some_iff.mp hr
      have bound := (endpoints a.represents.inside).2
      push_cast
      linarith
    | some b =>
      let q := between model a b (ordered a rfl b rfl)
      exact ⟨q.val,by simpa using q.property.1,by simpa using q.property.2⟩

/-- One gap sample before, between, and after all finite candidates. -/
def cutPoint (model : RealModel K) (lo : Option (Root model)) :
    (rs : List (Root model)) → rs.Pairwise (fun a b => a.value < b.value) →
    (∀ a ∈ lo, ∀ b ∈ rs, a.value < b.value) → Fin (rs.length+1) → ℚ
  | [], _, _ => fun _ => (gap model lo none (by simp)).val
  | r :: rs, ordered, lower =>
    Fin.cases (gap model lo (some r) (by simpa using fun a ha => lower a ha r (List.mem_cons_self))).val
      (cutPoint model (some r) rs (List.pairwise_cons.mp ordered).2
        (by simpa using (List.pairwise_cons.mp ordered).1))

theorem cutPoint_after (model : RealModel K) (lo : Option (Root model)) (rs : List (Root model))
    (ordered : rs.Pairwise (fun a b => a.value < b.value))
    (lower : ∀ a ∈ lo, ∀ b ∈ rs, a.value < b.value) (i : Fin (rs.length+1)) :
    ∀ a ∈ lo, a.value < (cutPoint model lo rs ordered lower i : ℝ) := by
  induction rs generalizing lo with
  | nil => exact (gap model lo none (by simp)).property.1
  | cons r rs ih =>
    cases i using Fin.cases with
    | zero => exact (gap model lo (some r) _).property.1
    | succ i =>
      intro a ha
      have after := ih (some r) (List.pairwise_cons.mp ordered).2
        (by simpa using (List.pairwise_cons.mp ordered).1) i r rfl
      exact (lower a ha r (List.mem_cons_self)).trans after

theorem cutPoint_bracket (model : RealModel K) (lo : Option (Root model)) (rs : List (Root model))
    (ordered : rs.Pairwise (fun a b => a.value < b.value))
    (lower : ∀ a ∈ lo, ∀ b ∈ rs, a.value < b.value) (i : Fin rs.length) :
    (cutPoint model lo rs ordered lower i.castSucc : ℝ) < (rs.get i).value ∧
      (rs.get i).value < (cutPoint model lo rs ordered lower i.succ : ℝ) := by
  induction rs generalizing lo with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    cases i using Fin.cases with
    | zero =>
      constructor
      · exact (gap model lo (some r) _).property.2 r rfl
      · exact cutPoint_after model (some r) rs _ _ 0 r rfl
    | succ i =>
      simpa [cutPoint,Fin.castSucc_succ,List.get_eq_getElem] using
        ih (some r) (List.pairwise_cons.mp ordered).2
          (by simpa using (List.pairwise_cons.mp ordered).1) i

structure System (model : RealModel K) (p : StraightSpecialization.Source K) where
  roots : List (Root model)
  ordered : roots.Pairwise (fun a b => a.value < b.value)
  sound : ∀ r ∈ roots, PolynomialData.evalHom model.hom r.value (StraightSpecialization.candidate p) = 0
  complete : ∀ h, PolynomialData.evalHom model.hom h (StraightSpecialization.candidate p) = 0 →
    ∃ r ∈ roots, r.value = h
  cuts : Vector ℚ (roots.length+1)
  bracket : ∀ i : Fin roots.length,
    (cuts.get i.castSucc : ℝ) < (roots.get i).value ∧ (roots.get i).value < (cuts.get i.succ : ℝ)

/-- Production isolates just the nonzero normalized endpoint polynomial.
A finite candidate with no incoming real roots is still retained. -/
def make (model : RealModel K) (p : StraightSpecialization.Source K)
    (nonempty : (StraightSpecialization.normalize p).2 ≠ []) : System model p := by
  let rs := StraightSpecialization.candidates model p
  have ordered : rs.Pairwise (fun a b => a.value < b.value) := roots_ordered _ _
  let point := cutPoint model none rs ordered (by simp)
  let cuts := Vector.ofFn point
  have get (i : Fin (rs.length+1)) : cuts.get i = point i := by
    simp [cuts,Vector.get]
    exact congrArg point (Fin.ext rfl)
  have nz : realPoly model.hom (StraightSpecialization.candidate p).coefficients ≠ 0 := by
    rw [ne_eq,realPoly,Polynomial.map_eq_zero_iff model.hom.injective]
    intro zero
    apply StraightSpecialization.head_nonzero p nonempty
    apply PolynomialData.polynomial_injective
    rw [PolynomialData.polynomial_zero]
    exact zero
  refine ⟨rs,ordered,?_,?_,cuts,?_⟩
  · intro r hr
    have root := roots_sound model (isolate model (StraightSpecialization.candidate p).coefficients) hr
    simpa only [PolynomialData.evalHom_correct,PolynomialData.polynomial,realPoly,Polynomial.IsRoot.def] using root
  · intro h root
    apply roots_complete model (isolate model (StraightSpecialization.candidate p).coefficients) nz
    simpa only [PolynomialData.evalHom_correct,PolynomialData.polynomial,realPoly,Polynomial.IsRoot.def] using root
  · intro i
    simpa only [get] using cutPoint_bracket model none rs ordered (by simp) i

namespace System
variable {p : StraightSpecialization.Source K} (s : System model p)

theorem cuts_strictMono : StrictMono (fun i => (s.cuts.get i : ℝ)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (s.bracket i).1.trans (s.bracket i).2

theorem unique_between (i : Fin s.roots.length) (h : ℝ)
    (bounds : h ∈ Icc (s.cuts.get i.castSucc : ℝ) (s.cuts.get i.succ : ℝ))
    (root : PolynomialData.evalHom model.hom h (StraightSpecialization.candidate p) = 0) :
    h = (s.roots.get i).value := by
  obtain ⟨r,hr,eq⟩ := s.complete h root
  obtain ⟨j,rfl⟩ := List.get_of_mem hr
  have same : j = i := by
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with before | after
    · have order : j.succ ≤ i.castSucc := by simpa [Fin.le_def] using Nat.succ_le_of_lt before
      have bound := (s.bracket j).2.trans_le (s.cuts_strictMono.monotone order)
      rw [eq] at bound
      exact bound.not_ge bounds.1
    · have order : i.succ ≤ j.castSucc := by simpa [Fin.le_def] using Nat.succ_le_of_lt after
      have bound := (s.cuts_strictMono.monotone order).trans_lt (s.bracket j).1
      rw [eq] at bound
      exact bound.not_ge bounds.2
  subst j
  exact eq.symm

theorem no_candidate_below (h : ℝ) (bound : h ≤ (s.cuts.get 0 : ℝ)) :
    PolynomialData.evalHom model.hom h (StraightSpecialization.candidate p) ≠ 0 := by
  intro root
  obtain ⟨r,hr,eq⟩ := s.complete h root
  obtain ⟨i,rfl⟩ := List.get_of_mem hr
  have below := (s.cuts_strictMono.monotone (Fin.zero_le i.castSucc)).trans_lt (s.bracket i).1
  rw [eq] at below
  exact below.not_ge bound

theorem no_candidate_above (h : ℝ) (bound : (s.cuts.get (Fin.last s.roots.length) : ℝ) ≤ h) :
    PolynomialData.evalHom model.hom h (StraightSpecialization.candidate p) ≠ 0 := by
  intro root
  obtain ⟨r,hr,eq⟩ := s.complete h root
  obtain ⟨i,rfl⟩ := List.get_of_mem hr
  have above := (s.bracket i).2.trans_le (s.cuts_strictMono.monotone (Fin.le_last i.succ))
  rw [eq] at above
  exact above.not_ge bound
end System
end CertifiedTopology.CandidateFences
