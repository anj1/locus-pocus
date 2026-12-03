module

public import CertifiedTopology.StraightAlgebraicChart
public import CertifiedTopology.StraightChart
public import CertifiedTopology.CADPrefix

@[expose] public section

namespace CertifiedTopology.StraightDispatch

open Set ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

def baseForm (model : RealModel K) : Code K 1 → SignFormula K 1
  | .lift .origin p i => univariateCell model p i

theorem baseForm_correct (model : RealModel K) (b : Code K 1) (reg : RegularCode model b)
    (x : Fin 1 → ℝ) : (baseForm model b).holds model x ↔ x ∈ b.carrier model := by
  cases b with
  | lift z p i =>
    cases z
    exact univariateCell_correct model p i x (reg.2 Fin.elim0 (mem_univ _)).1

/-- Compare the original one-dimensional CAD codes, including their source polynomial. -/
def baseKey : Code K 1 → Poly K 0 × ℕ
  | .lift .origin p row => (p, row)

theorem baseKey_injective : Function.Injective (baseKey (K := K)) := by
  intro a b h
  let rebuild (k : Poly K 0 × ℕ) : Code K 1 := .lift .origin k.1 k.2
  have restore (c : Code K 1) : rebuild (baseKey c) = c := by
    cases c with
    | lift base p i => cases base; rfl
  exact (restore a).symm.trans ((congrArg rebuild h).trans (restore b))

def sameBase (a b : Code K 1) : Bool := decide (baseKey a = baseKey b)

/-- A matrix valid off an original base interval. The base identity lets callers
combine it with the closure computed inside the cylinder over that interval. -/
structure Trace (b : ComputableCAD.Cell model 1) (code : Code K 2) where
  form : SignFormula K 2
  base_eq : prefixCode 1 1 code = b.code
  correct : ∀ x, dropLast x ∉ b.carrier →
    (form.holds model x ↔ x ∈ closure (code.carrier model))

structure StackBoundary (model : RealModel K) where
  base : ComputableCAD.Cell model 1
  source : Poly K 1
  rowCount : ℕ
  forms : Fin rowCount → SignFormula K 2
  correct : ∀ row x, dropLast x ∉ base.carrier → ((forms row).holds model x ↔
    x ∈ closure ((Code.lift base.code source row.val).carrier model))

/-- A row from another interval, a different source, or outside the certified
stack is uncovered. Selected rows keep their original absolute rank. -/
def StackBoundary.lookup (s : StackBoundary model) :
    (code : Code K 2) → Option (Trace s.base code)
  | .lift base p i => by
    if hb : baseKey base = baseKey s.base.code then
      if hp : p = s.source then
        if hi : i < s.rowCount then
          have eq := baseKey_injective hb
          refine some ⟨s.forms ⟨i,hi⟩,eq,?_⟩
          rw [eq,hp]
          exact s.correct ⟨i,hi⟩
        else exact none
      else exact none
    else exact none

/-- The fiber test and every row description use the original coefficient field,
including when the base endpoint requires an algebraic extension. -/
structure EndpointRows (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (e : StraightEndpoints.RootEndpoint b) where
  fiber : SignFormula K 2
  fiber_correct : ∀ x, fiber.holds model x ↔ x 0 = e.root.value
  rows : (row : Fin (2 * StraightLiftCertificate.sectionCount b ps + 1)) →
    {f : SignFormula K 2 // ∀ z, f.holds model ![e.root.value,z] ↔
      ![e.root.value,z] ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model)}

def atEndpoint (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (hints : List K)
    (e : StraightEndpoints.RootEndpoint b) : Option (EndpointRows b ps e) := by
  match StraightEndpoints.scalar? e.root hints with
  | some a =>
    match StraightChart.traceRows b ps inv a.val e.reverse
        (by simpa only [a.property] using e.positive) (by simpa only [a.property] using e.germ) with
    | none => exact none
    | some chart =>
      refine some ⟨.atom (Multi.coordinate 0 - Multi.constant a.val) .on,?_,fun row => ?_⟩
      · intro x
        simp only [SignFormula.holds.eq_2,map_sub,Multi.eval_coordinate,Multi.eval_constant,
          side_on,sub_eq_zero,a.property]
      · refine ⟨(chart row).val.rename (fun _ => 1),fun z => ?_⟩
        have vertical : (![e.root.value,z] : Fin 2 → ℝ) ∘ (fun _ : Fin 1 => (1 : Fin 2)) = ![z] := by
          ext i
          fin_cases i
          rfl
        rw [SignFormula.rename_correct,vertical,(chart row).property,a.property]
  | none =>
    match StraightAlgebraicChart.traceRows b ps inv e.root e.reverse e.positive e.germ with
    | none => exact none
    | some chart =>
      refine some ⟨(isolatedCut model e.root .on).rename Fin.castSucc,fun x => ?_,chart⟩
      rw [SignFormula.rename_correct,isolatedCut_correct,side_on,sub_eq_zero]
      rfl

abbrev Rows (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (points : List (StraightEndpoints.RootEndpoint b)) :=
  (row : Fin (2 * StraightLiftCertificate.sectionCount b ps + 1)) →
    {f : SignFormula K 2 // ∀ x : Fin 2 → ℝ, f.holds model x ↔
      (∃ e ∈ points, x 0 = e.root.value) ∧
        x ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model)}

/-- Produce each endpoint's simultaneous specialization once. Every selected
row then reads its height formula from the same checked stack data. -/
def traceEndpoints (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (hints : List K) :
    (points : List (StraightEndpoints.RootEndpoint b)) → Option (Rows b ps points)
  | [] => some (fun _ => ⟨.truth false,by simp [SignFormula.holds]⟩)
  | e :: rest => do
    let chart ← atEndpoint b ps inv hints e
    let tail ← traceEndpoints b ps inv hints rest
    return fun row => ⟨.or (.and chart.fiber (chart.rows row).val) (tail row).val, by
      intro x
      rw [SignFormula.holds.eq_5,SignFormula.holds.eq_4,chart.fiber_correct,(tail row).property x]
      have first : (x 0 = e.root.value ∧ (chart.rows row).val.holds model x) ↔
          x 0 = e.root.value ∧
            x ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model) := by
        apply and_congr_right
        intro hx
        have point : ![e.root.value,x 1] = x := by
          ext i
          fin_cases i <;> simp [hx]
        simpa only [point] using (chart.rows row).property (x 1)
      rw [first]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]⟩

theorem base_mem_closure {n : ℕ} (b : ComputableCAD.Cell model n) (p : Poly K n) (i : ℕ)
    (x : Fin (n+1) → ℝ) (hx : x ∈ closure ((Code.lift b.code p i).carrier model)) :
    dropLast x ∈ closure b.carrier := by
  have h : (Code.lift b.code p i).carrier model ⊆ dropLast ⁻¹' closure b.carrier :=
    fun _ hp => subset_closure hp.1
  exact closure_minimal h (isClosed_closure.preimage
    (continuous_pi fun j => continuous_apply j.castSucc)) hx

def fromBase (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (hints : List K) : Option (StackBoundary model) := by
  match StraightEndpoints.selectRoots? b with
  | none => exact none
  | some selection =>
    match traceEndpoints b ps inv hints selection.points with
    | none => exact none
    | some rows =>
      refine some ⟨b,stackSource b ps,2 * StraightLiftCertificate.sectionCount b ps + 1,
        fun row => (rows row).val,?_⟩
      intro row x outside
      rw [(rows row).property]
      exact ⟨And.right,fun hx => ⟨selection.covers (dropLast x)
        (base_mem_closure b _ _ x hx) outside,hx⟩⟩

/-- Reconstruct the same one-dimensional projection used for the selected
lift. The caller can exclude intervals with no requested moving rows before
any endpoint specialization. Unsupported intervals use the ordinary fallback. -/
def fromProjection (model : RealModel K) (ps : List (Poly K 1))
    (needed : Code K 1 → Bool := fun _ => true) : List (StackBoundary model) :=
  let projection := ComputableCAD.project ps
  let hints := StraightEndpoints.linearCenters projection
  let base := ComputableCAD.cad model 1 projection
  base.cells.attach.filterMap fun b =>
    if needed b.val.code then fromBase b.val ps (base.invariant b.val b.property) hints else none

end CertifiedTopology.StraightDispatch
