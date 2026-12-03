module

public import CertifiedTopology.CADArcDispatch
public import CertifiedTopology.VerticalBoundary

@[expose] public section

namespace CertifiedTopology.CADArcFactory
open Set ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

abbrev VerticalRows {a : ComputableCAD.Cell model 1} {b : ComputableCAD.Cell model 2} {q : Poly K 1}
    (data : VerticalBase.Data a b q) (ps : List (Poly K 2)) (points : List (VerticalEndpoints.Endpoint a data)) :=
  (row : Fin (2*StraightLiftCertificate.sectionCount b ps+1)) →
    {f : SignFormula K 3 // ∀ point, f.holds model point ↔
      (∃ e ∈ points, dropLast point = e.point.value) ∧
        point ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model)}

def verticalEndpoints {a : ComputableCAD.Cell model 1} {b : ComputableCAD.Cell model 2} {q : Poly K 1}
    (data : VerticalBase.Data a b q) (ps : List (Poly K 2)) (inv : b.Invariant (ComputableCAD.project ps)) :
    (points : List (VerticalEndpoints.Endpoint a data)) → Option (VerticalRows data ps points)
  | [] => some (fun _ => ⟨.truth false,by simp [SignFormula.holds]⟩)
  | e :: rest => do
    let first ← VerticalBoundary.produce data e ps inv
    let tail ← verticalEndpoints data ps inv rest
    return fun row => ⟨.or (.and (e.fiber.rename Fin.castSucc) (first.forms row)) (tail row).val,by
      intro point
      rw [SignFormula.holds.eq_5,SignFormula.holds.eq_4,SignFormula.rename_correct,e.fiber_correct,(tail row).property point]
      have eq : (dropLast point = e.point.value ∧ (first.forms row).holds model point) ↔
          dropLast point = e.point.value ∧ point ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model) := by
        apply and_congr_right
        exact fun hx => first.correct row point hx
      change ((dropLast point = e.point.value ∧ (first.forms row).holds model point) ∨ _) ↔ _
      rw [eq]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]⟩

def verticalFromBase (a : ComputableCAD.Cell model 1) (dimension : a.code.dimension = 0)
    (b : ComputableCAD.Cell model 2) (q : Poly K 1) (j : ℕ) (code : b.code = .lift a.code q j)
    (ps : List (Poly K 2)) (inv : b.Invariant (ComputableCAD.project ps)) :
    Option (CADArcDispatch.StackBoundary model) := by
  match VerticalBase.produce a dimension b q j code with
  | none => exact none
  | some data =>
    match VerticalEndpoints.select a dimension data with
    | none => exact none
    | some selection =>
      match verticalEndpoints data ps inv selection.points with
      | none => exact none
      | some forms =>
        refine some ⟨b,stackSource b ps,2*StraightLiftCertificate.sectionCount b ps+1,
          fun row => (forms row).val,by
            intro row point outside
            rw [(forms row).property]
            constructor
            · exact And.right
            · intro hit
              refine ⟨?_,hit⟩
              have base := StraightDispatch.base_mem_closure b (stackSource b ps) row.val point hit
              exact selection.covers (dropLast point) base outside⟩
      

/-- Choose the varying coordinate from the computed CAD geometry. Curved
sections use elimination and branch counts; vertical sectors use exact
straight germs after fixing their algebraic prefix coordinate. -/
def fromProjection (model : RealModel K) (ps : List (Poly K 2))
    (needed : Code K 2 → Bool := fun _ => true) : List (CADArcDispatch.StackBoundary model) :=
  let qs : List (Poly K 1) := ComputableCAD.project (n := 2) ps
  let base := ComputableCAD.cad model 1 (ComputableCAD.project qs)
  base.cells.attach.flatMap fun (a : {a // a ∈ base.cells}) =>
    let aInv := base.invariant a.val a.property
    let stack := ComputableCAD.lift a.val qs aInv
    stack.cells.attach.filterMap fun (b : {b // b ∈ stack.cells}) =>
      let row := CADArcCounts.rowNumber b.val.code
      if needed b.val.code then
        if dimension : a.val.code.dimension = 0 then
          have code : b.val.code = .lift a.val.code (stackSource a.val qs) row := by
            obtain ⟨j,_,eq⟩ := CADArcGeometry.lift_row a.val qs aInv b.property
            have index : row = j := by simp only [row,eq,CADArcCounts.rowNumber]
            exact index.symm ▸ eq
          verticalFromBase a.val dimension b.val (stackSource a.val qs) row code ps (stack.invariant b.val b.property)
        else if odd : row % 2 = 1 then
          if small : row/2 < StraightLiftCertificate.sectionCount a.val qs then
            let i : Fin (StraightLiftCertificate.sectionCount a.val qs) := ⟨row/2,small⟩
            have code : b.val.code = .lift a.val.code (stackSource a.val qs) (2*i.val+1) := by
              obtain ⟨j,_,eq⟩ := CADArcGeometry.lift_row a.val qs aInv b.property
              have index : row = j := by simp only [row,eq,CADArcCounts.rowNumber]
              rw [eq]
              congr 1
              dsimp [i]
              omega
            CADArcDispatch.fromBase a.val qs aInv b.val i code ps (stack.invariant b.val b.property)
          else none
        else none
      else none

end CertifiedTopology.CADArcFactory
