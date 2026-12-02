module

public import CertifiedTopology.ClosedDescriptions

@[expose] public section

namespace CertifiedTopology.CADDecision

open Set ExecutableIsolation CylindricalData ComputableCAD CADStacks AlgebraicRoot

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- Extend a certified closure through an independent height coordinate. The
base can be a moving stack row. Only the new height must have a fixed slice. -/
def fixedLiftClosure? (model : RealModel K) (b : Code K n) (p : Poly K n) (row : ℕ)
    (regular : RegularCode model (.lift b p row))
    (nonempty : ((Code.lift b p row).carrier model).Nonempty)
    (base : {f : SignFormula K n // (Prenex.matrix f).carrier model = closure (b.carrier model)}) :
    Option {f : SignFormula K (n+1) //
      (Prenex.matrix f).carrier model = closure ((Code.lift b p row).carrier model)} := by
  match fixed : fixedSource p with
  | none => exact none
  | some q =>
    let slice := fixedRow model q row
    let height := (closedSlice model slice).rename (fun _ : Fin 1 => Fin.last n)
    refine some ⟨.and (base.val.rename Fin.castSucc) height, ?_⟩
    let interval : Set ℝ := {z | Univariate.contains (mapSlice Root.value slice) z}
    have product : (Code.lift b p row).carrier model =
        (splitCoordinates n) ⁻¹' (b.carrier model ×ˢ interval) := by
      ext x
      change (dropLast x ∈ b.carrier model ∧ _) ↔ (dropLast x ∈ b.carrier model ∧ _)
      apply and_congr_right
      intro hx
      exact Iff.of_eq (congrArg (fun s => Univariate.contains s (last x))
        (fixedRow_correct model p (dropLast x) (regular.2 _ hx).1 fixed row).symm)
    have occupied : interval.Nonempty := by
      obtain ⟨x,hx⟩ := nonempty
      rw [product] at hx
      exact ⟨last x,hx.2⟩
    ext x
    rw [product, ← Homeomorph.preimage_closure, closure_prod_eq]
    change ((base.val.rename Fin.castSucc).holds model x ∧ height.holds model x) ↔
      dropLast x ∈ closure (b.carrier model) ∧ last x ∈ closure interval
    rw [SignFormula.rename_correct]
    apply and_congr (Set.ext_iff.mp base.property (dropLast x))
    dsimp only [height]
    rw [SignFormula.rename_correct, closedSlice_correct, closedInterval_eq _ occupied]
    rfl

end CertifiedTopology.CADDecision
