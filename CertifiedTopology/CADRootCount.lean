module

public import CertifiedTopology.ComputableCAD
public import CertifiedTopology.CellRank

@[expose] public section

namespace CertifiedTopology.ComputableCAD

open Polynomial ExecutableIsolation CylindricalData Filter
open scoped Topology

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {model : RealModel K}

private theorem sortedRoots_zero : sortedRoots (0 : ℝ[X]) = [] := by
  apply List.eq_nil_iff_length_eq_zero.mpr
  simp [sortedRoots]

def evalAtCut (p : Poly K n) (cut : Multi K n) : Multi K n :=
  p.evaluate cut

omit [IsStrictOrderedRing K] in
private theorem evalAtCut_correct (p : Poly K n) (cut : Multi K n) (x : Fin n → ℝ) :
    Multi.evalHom model.hom x (evalAtCut p cut) =
      (specialized model p x).eval (Multi.evalHom model.hom x cut) := by
  let ev := Multi.evalHom model.hom x
  change ev (DensePolynomial.eval₂ (RingHom.id _) cut p.coefficients) =
    (Polynomial.map ev (DensePolynomial.polynomial p.coefficients)).eval (ev cut)
  rw [← DensePolynomial.eval₂_correct]
  induction p.coefficients with
  | nil => simp [DensePolynomial.eval₂]
  | cons a ps ih => simp [DensePolynomial.eval₂]

/-- The squarefree decision keeps roots delineable over the base cell.
    Testing at the cutoff keeps each root on the same side of it. -/
def rootCountTests (p : Poly K n) (cut : Multi K n) : List (Multi K n) :=
  evalAtCut p cut :: reduceTests (singleProgram p).tests

def belowCut (s : ExactPoint model n) (cut : Multi K n)
    (r : AlgebraicRoot.Root s.model) : Bool :=
  let a := s.extend (AlgebraicRoot.rootSample s.model r).val
  decide (a.point (Fin.last n) < Multi.evalHom a.coefficients (fun i => a.point i.castSucc) cut)

private theorem belowCut_correct (s : ExactPoint model n) (cut : Multi K n)
    (r : AlgebraicRoot.Root s.model) :
    belowCut s cut r = true ↔ r.value < Multi.evalHom model.hom s.value cut := by
  let v := AlgebraicRoot.rootSample s.model r
  let a := s.extend v.val
  change decide (a.point (Fin.last n) < Multi.evalHom a.coefficients (fun i => a.point i.castSucc) cut) = true ↔ _
  rw [decide_eq_true_eq, ← a.model.strictMono.lt_iff_lt]
  have he := s.value_extend v.val
  have hlast : a.model.hom (a.point (Fin.last n)) = r.value := by
    change a.value (Fin.last n) = r.value
    rw [he, Fin.snoc_last]
    exact v.property
  have hcut : a.model.hom (Multi.evalHom a.coefficients (fun i => a.point i.castSucc) cut) =
      Multi.evalHom model.hom s.value cut := by
    have ev := a.value_eval ((PolynomialData.constant cut : Poly K n) : Multi K (n+1))
    rw [show s.value = (fun i : Fin n => a.value i.castSucc) by rw [he]; funext i; simp]
    change a.model.hom (PolynomialData.evalHom _ _ (PolynomialData.constant cut)) =
      PolynomialData.evalHom _ _ (PolynomialData.constant cut) at ev
    simpa only [PolynomialData.evalHom_constant] using ev
  rw [hlast, hcut]

/-- Count distinct roots strictly below the cutoff in the sample's exact field.
    A nullified fiber contributes zero roots, as in CAD lifting. -/
def rootCountAt (s : ExactPoint model n) (p : Poly K n) (cut : Multi K n) : ℕ :=
  let rs := AlgebraicRoot.roots s.model (isolate s.model (s.fiber p).coefficients)
  (rs.filter (belowCut s cut)).length

theorem rootCountAt_correct (s : ExactPoint model n) (p : Poly K n) (cut : Multi K n) :
    rootCountAt s p cut =
      countBelow (sortedRoots (specialized model p s.value)) (Multi.evalHom model.hom s.value cut) := by
  classical
  let res := isolate s.model (s.fiber p).coefficients
  let rs := AlgebraicRoot.roots s.model res
  have e : realPoly s.model.hom (s.fiber p).coefficients = specialized model p s.value := s.fiber_correct p
  have roots : rs.map AlgebraicRoot.Root.value = sortedRoots (specialized model p s.value) := by
    by_cases hz : specialized model p s.value = 0
    · cases hr : res.roots with
      | all =>
        rw [hz, sortedRoots_zero]
        unfold rs AlgebraicRoot.roots
        split <;> simp_all
      | finite ws =>
        have h := res.correct
        rw [hr, e] at h
        exact (h.1 hz).elim
    · apply roots_eq_sorted hz (List.pairwise_map.mpr (AlgebraicRoot.roots_ordered _ _))
      intro x
      rw [List.mem_map]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [← e]
        exact AlgebraicRoot.roots_sound _ _ hr
      · intro hx
        rw [← e] at hx
        exact AlgebraicRoot.roots_complete _ _ (fun h => hz (e.symm.trans h)) hx
  unfold rootCountAt countBelow
  rw [← roots, List.filter_map, List.length_map]
  apply congrArg List.length
  apply congrArg (fun f => List.filter f rs)
  funext r
  apply Bool.eq_iff_iff.mpr
  simpa only [Function.comp_apply, decide_eq_true_eq] using belowCut_correct s cut r

theorem rootCount_correct (b : Cell model n) (p : Poly K n) (cut : Multi K n)
    (inv : b.Invariant (rootCountTests p cut)) (x : Fin n → ℝ) (hx : x ∈ b.carrier) :
    rootCountAt b.sample p cut =
      countBelow (sortedRoots (specialized model p x)) (Multi.evalHom model.hom x cut) := by
  classical
  rw [rootCountAt_correct]
  let _ : PreconnectedSpace b.carrier := isPreconnected_iff_preconnectedSpace.mp b.connected
  let s : b.carrier := ⟨b.sample.value, b.sample_mem⟩
  let y : b.carrier := ⟨x, hx⟩
  let bound (v : b.carrier) := Multi.evalHom model.hom v.val cut
  have boundContinuous : Continuous bound :=
    (Multi.continuous_eval model.hom cut).comp continuous_subtype_val
  obtain ⟨P, hP⟩ := exists_singleFamily_of_tests b p
    (fun v hv q hq => inv v hv q (List.mem_cons_of_mem _ hq))
  let r := P.rootSection s
  have root (i : Fin (P.roots s).card) (v : b.carrier) : (P.poly v).IsRoot (r i v) :=
    (P.mem_roots v _).mp (P.section_mem s v i)
  have roots (v : b.carrier) : List.ofFn (fun i => r i v) = sortedRoots (specialized model p v.val) := by
    by_cases hp : specialized model p v.val = 0
    · rw [hp, sortedRoots_zero]
      apply List.eq_nil_iff_length_eq_zero.mpr
      rw [List.length_ofFn]
      apply Nat.eq_zero_of_not_pos
      intro h
      exact ((hP v _).mp (root ⟨0, h⟩ v)).1 hp
    · apply roots_eq_sorted hp (List.pairwise_ofFn.mpr fun _ _ h => P.section_order s v h)
      intro t
      rw [List.mem_ofFn]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ ((hP v _).mp (root i v)).2,
        fun ht => P.exists_section s v ((P.mem_roots v _).mpr ((hP v t).mpr ⟨hp, ht⟩))⟩
  have below (i : Fin (P.roots s).card) (v : b.carrier) : r i v < bound v ↔ r i s < bound s := by
    have boundRoot (w : b.carrier) : (P.poly w).IsRoot (bound w) ↔ (P.poly s).IsRoot (bound s) := by
      have signs := (inv w.val w.property _ (List.mem_cons_self)).trans
        (inv s.val s.property _ (List.mem_cons_self)).symm
      have eq := (side_congr signs).2.1
      rw [evalAtCut_correct, evalAtCut_correct] at eq
      rw [hP, hP]
      exact and_congr (iff_of_true ((hP w _).mp (root i w)).1 ((hP s _).mp (root i s)).1) eq
    have equal (w : b.carrier) : r i w = bound w ↔ r i s = bound s := by
      by_cases h : (P.poly s).IsRoot (bound s)
      · exact P.same_root P P (fun _ _ => ⟨fun h => ⟨h, h⟩, And.left⟩) _ _ (P.continuous_section s i)
          boundContinuous (root i) (fun w => (boundRoot w).mpr h) w s
      · exact iff_of_false (fun e => h ((boundRoot w).mp (e ▸ root i w))) (fun e => h (e ▸ root i s))
    have lc : IsLocallyConstant (fun w => r i w < bound w) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro w
      rcases lt_trichotomy (r i w) (bound w) with h | h | h
      · filter_upwards [(isOpen_lt (P.continuous_section s i) boundContinuous).mem_nhds h] with u hu
        exact propext (iff_of_true hu h)
      · exact Filter.Eventually.of_forall fun u =>
          propext (iff_of_false ((equal u).mpr ((equal w).mp h) ▸ lt_irrefl _) (h ▸ lt_irrefl _))
      · filter_upwards [(isOpen_lt boundContinuous (P.continuous_section s i)).mem_nhds h] with u hu
        exact propext (iff_of_false hu.not_gt h.not_gt)
    exact Iff.of_eq (lc.apply_eq_of_preconnectedSpace v s)
  have count (v : b.carrier) :
      countBelow (sortedRoots (specialized model p v.val)) (bound v) =
        ((List.finRange (P.roots s).card).filter (fun i => decide (r i s < bound s))).length := by
    rw [← roots, List.ofFn_eq_map, countBelow, List.filter_map, List.length_map]
    apply congrArg List.length
    apply congrArg (fun f => List.filter f (List.finRange (P.roots s).card))
    funext i
    apply Bool.eq_iff_iff.mpr
    simpa only [Function.comp_apply, decide_eq_true_eq] using below i v
  exact (count s).trans (count y).symm

end CertifiedTopology.ComputableCAD
