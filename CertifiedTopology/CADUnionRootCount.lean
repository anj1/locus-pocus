module

public import CertifiedTopology.CADRootCount

@[expose] public section

namespace CertifiedTopology.ComputableCAD
open Polynomial ExecutableIsolation CylindricalData Filter
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} {model : RealModel K}

/-- Refining the base can change the pruned source expression, but cannot
change the ordered union of roots on their common domain. -/
theorem stackSource_roots_eq (b c : Cell model n) (ps : List (Poly K n))
    (binv : b.Invariant (project ps)) (cinv : c.Invariant (project ps))
    (x : Fin n → ℝ) (hb : x ∈ b.carrier) (hc : x ∈ c.carrier) :
    sortedRoots (specialized model (stackSource b ps) x) =
      sortedRoots (specialized model (stackSource c ps) x) := by
  have bs := stackSource_spec b ps binv ⟨x,hb⟩
  have cs := stackSource_spec c ps cinv ⟨x,hc⟩
  apply roots_eq_sorted cs.1 (sortedRoots_order _)
  intro z
  exact (mem_sortedRoots bs.1 z).trans ((bs.2 z).trans (cs.2 z).symm)

/-- Reuse the lift's separate root sources and deduplicate their exact
sample roots, rather than isolating the expanded product. -/
def unionCountsAt (s : ExactPoint model n) (ps : List (Poly K n)) {f : ℕ}
    (cuts : Vector (Multi K n) f) : Vector ℕ f :=
  let polys := ps.dedup.map fun p => (s.fiber p).coefficients
  let rs := AlgebraicRoot.unionRoots s.model polys
  cuts.map fun cut => (rs.filter (belowCut s cut)).length

theorem unionCountsAt_correct (b : Cell model n) (ps : List (Poly K n)) {f : ℕ}
    (cuts : Vector (Multi K n) f) (inv : b.Invariant (project ps)) (i : Fin f) :
    (unionCountsAt b.sample ps cuts).get i =
      countBelow (sortedRoots (specialized model (stackSource b ps) b.sample.value))
        (Multi.evalHom model.hom b.sample.value (cuts.get i)) := by
  classical
  let polys := ps.dedup.map fun p => (b.sample.fiber p).coefficients
  let rs := AlgebraicRoot.unionRoots b.sample.model polys
  have hr := AlgebraicRoot.unionRoots_spec b.sample.model polys
  have shared := stackSource_spec b ps inv ⟨b.sample.value,b.sample_mem⟩
  have sorted : rs.map AlgebraicRoot.Root.value =
      sortedRoots (specialized model (stackSource b ps) b.sample.value) := by
    apply roots_eq_sorted shared.1 hr.1
    intro z
    rw [hr.2,shared.2]
    simp only [polys,List.mem_map,List.mem_dedup,exists_exists_and_eq_and]
    exact exists_congr fun p => and_congr_right fun _ => by rw [b.sample.fiber_correct p]
  have get : (unionCountsAt b.sample ps cuts).get i =
      (rs.filter (belowCut b.sample (cuts.get i))).length := by
    simp [unionCountsAt,rs,polys,Vector.get]
    congr 3
  rw [get,← sorted,countBelow,List.filter_map,List.length_map]
  apply congrArg List.length
  apply congrArg (fun f => List.filter f rs)
  funext r
  apply Bool.eq_iff_iff.mpr
  simpa only [Function.comp_apply,decide_eq_true_eq] using belowCut_correct b.sample (cuts.get i) r

/-- Reuse the union family already certified by lifting. Recompiling the
product's squarefree decision program is unnecessary and can be enormous. -/
theorem union_rootCount_uniform (b : Cell model n) (ps : List (Poly K n)) (cut : Multi K n)
    (inv : b.Invariant (project ps))
    (fence : ∀ f ∈ ps, b.Invariant [evalAtCut f cut]) (x : Fin n → ℝ) (hx : x ∈ b.carrier) :
    countBelow (sortedRoots (specialized model (stackSource b ps) b.sample.value))
      (Multi.evalHom model.hom b.sample.value cut) =
      countBelow (sortedRoots (specialized model (stackSource b ps) x)) (Multi.evalHom model.hom x cut) := by
  classical
  let _ : PreconnectedSpace b.carrier := isPreconnected_iff_preconnectedSpace.mp b.connected
  let s : b.carrier := ⟨b.sample.value, b.sample_mem⟩
  let y : b.carrier := ⟨x, hx⟩
  let bound (v : b.carrier) := Multi.evalHom model.hom v.val cut
  have boundContinuous : Continuous bound :=
    (Multi.continuous_eval model.hom cut).comp continuous_subtype_val
  obtain ⟨P, hP⟩ := exists_unionFamily b ps inv
  let p := stackSource b ps
  let r := P.rootSection s
  have root (i : Fin (P.roots s).card) (v : b.carrier) : (P.poly v).IsRoot (r i v) :=
    (P.mem_roots v _).mp (P.section_mem s v i)
  have roots (v : b.carrier) : List.ofFn (fun i => r i v) = sortedRoots (specialized model p v.val) := by
    apply roots_eq_sorted (stackSource_spec b ps inv v).1
      (List.pairwise_ofFn.mpr fun _ _ h => P.section_order s v h)
    intro t
    rw [List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (hP v _).mp (root i v),
      fun ht => P.exists_section s v ((P.mem_roots v _).mpr ((hP v t).mpr ht))⟩

  have below (i : Fin (P.roots s).card) (v : b.carrier) : r i v < bound v ↔ r i s < bound s := by
    have boundRoot (w : b.carrier) : (P.poly w).IsRoot (bound w) ↔ (P.poly s).IsRoot (bound s) := by
      rw [hP,hP,(stackSource_spec b ps inv w).2,(stackSource_spec b ps inv s).2]
      apply exists_congr
      intro f
      apply and_congr_right
      intro hf
      have nz := not_congr (single_zero_stable b inv hf w s)
      have signs := (fence f hf w.val w.property _ (List.mem_singleton_self _)).trans (fence f hf s.val s.property _ (List.mem_singleton_self _)).symm
      have zeros := (side_congr signs).2.1
      rw [evalAtCut_correct,evalAtCut_correct] at zeros
      exact and_congr nz zeros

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

/-- Check a full vector of fence counts against one nearby sample, using
only the already lifted source family and sign tests at the fences. -/
def checkUnionCounts (b : Cell model n) (ps : List (Poly K n)) {f : ℕ}
    (cuts : Vector (Multi K n) f) (inv : b.Invariant (project ps))
    (fence : ∀ i p, p ∈ ps → b.Invariant [evalAtCut p (cuts.get i)]) (claimed : Vector ℕ f) :
    Option {counts : Vector ℕ f // ∀ i x, x ∈ b.carrier →
      counts.get i = countBelow (sortedRoots (specialized model (stackSource b ps) x))
        (Multi.evalHom model.hom x (cuts.get i))} :=
  let expected := unionCountsAt b.sample ps cuts
  if h : claimed = expected then some ⟨claimed,fun i x hx => by
    rw [h,unionCountsAt_correct b ps cuts inv i]
    exact union_rootCount_uniform b ps (cuts.get i) inv (fence i) x hx⟩
  else none

end CertifiedTopology.ComputableCAD
