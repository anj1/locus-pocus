module

public import CertifiedTopology.CADArcBoundary
public import CertifiedTopology.StraightDispatch
public import CertifiedTopology.StraightRow

@[expose] public section

namespace CertifiedTopology.CADArcDispatch
open Set ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

def baseKey (b : Code K 2) : (Poly K 0 × ℕ) × Poly K 1 × ℕ :=
  match b with | .lift a q i => (StraightDispatch.baseKey a,q,i)

theorem baseKey_injective : Function.Injective (baseKey (K := K)) := by
  intro a b eq
  cases a with
  | lift a p i =>
    cases b with
    | lift b q j =>
      have equal := Prod.mk.inj eq
      have prefixEq := StraightDispatch.baseKey_injective equal.1
      have tail := Prod.mk.inj equal.2
      cases prefixEq
      cases tail.1
      cases tail.2
      rfl

def sameBase (a b : Code K 2) : Bool := decide (baseKey a = baseKey b)

structure StackBoundary (model : RealModel K) where
  base : ComputableCAD.Cell model 2
  source : Poly K 2
  rowCount : ℕ
  forms : Fin rowCount → SignFormula K 3
  correct : ∀ row point, dropLast point ∉ base.carrier →
    ((forms row).holds model point ↔ point ∈ closure ((Code.lift base.code source row.val).carrier model))

abbrev EndpointRows (a : ComputableCAD.Cell model 1) (b : ComputableCAD.Cell model 2)
    (ps : List (Poly K 2)) (points : List (StraightEndpoints.RootEndpoint a)) :=
  (row : Fin (2*StraightLiftCertificate.sectionCount b ps+1)) →
    {f : SignFormula K 3 // ∀ point, f.holds model point ↔
      (∃ e ∈ points, point 0 = e.root.value) ∧
        point ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model)}

def endpoints (a : ComputableCAD.Cell model 1) (qs : List (Poly K 1))
    (aInv : a.Invariant (ComputableCAD.project qs))
    (b : ComputableCAD.Cell model 2) (i : Fin (StraightLiftCertificate.sectionCount a qs))
    (code : b.code = .lift a.code (stackSource a qs) (2*i.val+1))
    (ps : List (Poly K 2)) (inv : b.Invariant (ComputableCAD.project ps)) :
    (points : List (StraightEndpoints.RootEndpoint a)) → Option (EndpointRows a b ps points)
  | [] => some (fun _ => ⟨.truth false,by simp [SignFormula.holds]⟩)
  | e :: rest => do
    let first ← CADArcBoundary.produce a qs aInv b i code ps inv e
    let tail ← endpoints a qs aInv b i code ps inv rest
    let fiber : SignFormula K 3 := (isolatedCut model e.root .on).rename (fun _ : Fin 1 => (0 : Fin 3))
    return fun row => ⟨.or (.and fiber (first.forms row)) (tail row).val,by
      intro point
      have fiberEq : fiber.holds model point ↔ point 0 = e.root.value := by
        rw [SignFormula.rename_correct,isolatedCut_correct,side_on,sub_eq_zero]
        rfl
      rw [SignFormula.holds.eq_5,SignFormula.holds.eq_4,fiberEq,(tail row).property point]
      have firstEq : (point 0 = e.root.value ∧ (first.forms row).holds model point) ↔
          point 0 = e.root.value ∧
            point ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model) := by
        apply and_congr_right
        exact fun hx => first.correct row point hx
      rw [firstEq]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]⟩

def fromBase (a : ComputableCAD.Cell model 1) (qs : List (Poly K 1))
    (aInv : a.Invariant (ComputableCAD.project qs))
    (b : ComputableCAD.Cell model 2) (i : Fin (StraightLiftCertificate.sectionCount a qs))
    (code : b.code = .lift a.code (stackSource a qs) (2*i.val+1))
    (ps : List (Poly K 2)) (inv : b.Invariant (ComputableCAD.project ps)) : Option (StackBoundary model) := by
  match StraightEndpoints.selectRoots? a with
  | none => exact none
  | some selection =>
    match endpoints a qs aInv b i code ps inv selection.points with
    | none => exact none
    | some rows =>
      refine some ⟨b,stackSource b ps,2*StraightLiftCertificate.sectionCount b ps+1,
        fun row => (rows row).val,?_⟩
      intro row point outside
      rw [(rows row).property]
      constructor
      · exact And.right
      · intro hit
        refine ⟨?_,hit⟩
        have base := StraightDispatch.base_mem_closure b (stackSource b ps) row.val point hit
        have base' : dropLast point ∈ closure ((Code.lift a.code (stackSource a qs) (2*i.val+1)).carrier model) := by
          simpa only [ComputableCAD.Cell.carrier,← code] using base
        have prefixHit := StraightDispatch.base_mem_closure a (stackSource a qs) (2*i.val+1) (dropLast point) base'
        have away : dropLast (dropLast point) ∉ a.carrier := by
          intro inside
          have reg : RegularCode model (.lift a.code (stackSource a qs) (2*i.val+1)) := code ▸ b.regular
          have layers : ContinuousLayers model (.lift a.code (stackSource a qs) (2*i.val+1)) := code ▸ b.layers
          have member := CADArcGeometry.closure_over_prefix a.code (stackSource a qs) (2*i.val+1)
            (by omega) reg layers (dropLast point) inside base'
          apply outside
          simpa only [ComputableCAD.Cell.carrier,code] using member
        exact selection.covers (dropLast (dropLast point)) prefixHit away

def baseMatrix? (b : ComputableCAD.Cell model 2) :
    Option {f : SignFormula K 2 // ∀ x, f.holds model x ↔ x ∈ b.carrier} :=
  match eq : cellFormula model b.code with
  | .matrix f => some ⟨f,fun x => by
      have correct := cellFormula_correct model b.code b.regular x
      simpa only [eq,Prenex.holds,ComputableCAD.Cell.carrier] using correct⟩
  | _ => none

/-- Complete original-row closure: the closed vertical slice over the arc
plus the checked traces at every finite endpoint. -/
def StackBoundary.closure? (s : StackBoundary model) :
    (code : Code K 3) → RegularCode model code → ContinuousLayers model code →
      Option {f : SignFormula K 3 // (Prenex.matrix f).carrier model = closure (code.carrier model)}
  | .lift b q j,reg,layers => by
    if same : baseKey b = baseKey s.base.code then
      if source : q = s.source then
        if small : j < s.rowCount then
          match baseMatrix? s.base with
          | none => exact none
          | some base =>
            have baseEq := baseKey_injective same
            let inside := base.val.rename Fin.castSucc
            let trace := s.forms ⟨j,small⟩
            refine some ⟨.or (.and inside (closedRow q j)) (.and (.not inside) trace),?_⟩
            ext point
            have tested : inside.holds model point ↔ dropLast point ∈ b.carrier model := by
              rw [SignFormula.rename_correct]
              change base.val.holds model (dropLast point) ↔ _
              have eq := base.property (dropLast point)
              simpa only [ComputableCAD.Cell.carrier,← baseEq] using eq
            change (inside.holds model point ∧ _ ∨ ¬ inside.holds model point ∧ _) ↔ _
            rw [tested]
            by_cases hb : dropLast point ∈ b.carrier model
            · simp only [hb,true_and,not_true_eq_false,false_and,or_false]
              exact (closedRow_correct model q j point (reg.2 _ hb).1 (reg.2 _ hb).2).trans
                (closure_over_base b q j reg layers point hb).symm
            · simp only [hb,false_and,not_false_eq_true,true_and,false_or]
              have outside : dropLast point ∉ s.base.carrier := by
                simpa only [ComputableCAD.Cell.carrier,← baseEq] using hb
              have correct := s.correct ⟨j,small⟩ point outside
              simpa only [trace,← source,← baseEq] using correct
        else exact none
      else exact none
    else exact none

end CertifiedTopology.CADArcDispatch
