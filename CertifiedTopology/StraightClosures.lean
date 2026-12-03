module

public import CertifiedTopology.StraightDispatch
public import CertifiedTopology.CADArcFactory
public import CertifiedTopology.BoundaryLabels
public import CertifiedTopology.StraightCylinder
public import CertifiedTopology.StraightInterior
public import CertifiedTopology.StraightRow

@[expose] public section

namespace CertifiedTopology.StraightDispatch

open Set ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K} {n k : ℕ}

abbrev MatrixClosure (model : RealModel K) (code : Code K n) :=
  {f : SignFormula K n // (Prenex.matrix f).carrier model = closure (code.carrier model)}

/-- A stack above an isolated base point has no lateral boundary. -/
def pointBaseClosure? (b : Code K 1) (p : Poly K 1) (i : ℕ)
    (reg : RegularCode model (.lift b p i)) (layers : ContinuousLayers model (.lift b p i)) :
    Option (MatrixClosure model (.lift b p i)) := by
  cases b with
  | lift z source rank =>
    cases z
    if odd : rank % 2 = 1 then
      let b := Code.lift .origin source rank
      let base := (univariateCell model source rank).rename Fin.castSucc
      refine some ⟨.and base (closedRow p i), ?_⟩
      ext x
      have test : base.holds model x ↔ dropLast x ∈ b.carrier model :=
        (SignFormula.rename_correct model _ x _).trans (baseForm_correct model b reg.1 _)
      change (base.holds model x ∧ _) ↔ _
      rw [test]
      have closed := first_section_closed model source rank reg.1 odd
      have within : closure ((Code.lift b p i).carrier model) ⊆ dropLast ⁻¹' b.carrier model :=
        closure_minimal (fun _ hx => hx.1) (closed.preimage
          (continuous_pi fun j : Fin 1 => continuous_apply j.castSucc))
      constructor
      · rintro ⟨hx,hz⟩
        exact (closure_over_base b p i reg layers x hx).mpr
          ((closedRow_correct model p i x (reg.2 _ hx).1 (reg.2 _ hx).2).mp hz)
      · intro h
        have hx := within h
        exact ⟨hx, (closedRow_correct model p i x (reg.2 _ hx).1 (reg.2 _ hx).2).mpr
          ((closure_over_base b p i reg layers x hx).mp h)⟩
    else exact none

/-- Join the relative closure over the base interval to its certified traces
on every finite endpoint. The endpoint list and the row belong to the same lift. -/
def planarClosure? (charts : List (StackBoundary model)) (b : Code K 1)
    (p : Poly K 1) (i : ℕ) (reg : RegularCode model (.lift b p i))
    (layers : ContinuousLayers model (.lift b p i)) : Option (MatrixClosure model (.lift b p i)) :=
  charts.findSome? fun stack => (stack.lookup (.lift b p i)).map fun trace => by
    let base := (baseForm model b).rename Fin.castSucc
    exact ⟨.or (.and base (closedRow p i)) (.and (.not base) trace.form), by
      ext x
      have inside : base.holds model x ↔ dropLast x ∈ b.carrier model :=
        (SignFormula.rename_correct model _ x _).trans (baseForm_correct model b reg.1 _)
      change (base.holds model x ∧ (closedRow p i).holds model x ∨
        ¬ base.holds model x ∧ trace.form.holds model x) ↔ _
      rw [inside]
      by_cases hx : dropLast x ∈ b.carrier model
      · simp only [hx, true_and, not_true_eq_false, false_and, or_false]
        exact (closedRow_correct model p i x (reg.2 _ hx).1 (reg.2 _ hx).2).trans
          (closure_over_base b p i reg layers x hx).symm
      · simp only [hx, false_and, not_false_eq_true, true_and, false_or]
        apply trace.correct
        have eq : b = stack.base.code := trace.base_eq
        exact fun h => hx (eq.symm ▸ h)⟩

/-- Only moving planar rows with independent coordinates above them need a
straight-stack certificate. Other rows retain their existing closure path. -/
def requestedBase : {d : ℕ} → Code K d → Option (Code K 1)
  | 0, _ | 1, _ => none
  | 2, .lift b p _ => if (fixedSource p).isSome then none else some b
  | _+3, .lift b p _ => if (fixedSource p).isSome then requestedBase b else none

def planarSources : {d : ℕ} → List (Multi K d) → List (Multi K 2)
  | 0, _ | 1, _ => []
  | 2, ps => ps
  | _+3, ps => planarSources (ComputableCAD.project ps)

def fromStack (charts : List (StackBoundary model)) :
    {d : ℕ} → (code : Code K d) → RegularCode model code → ContinuousLayers model code →
      (code.carrier model).Nonempty → Option (MatrixClosure model code)
  | 0, _, _, _, _ | 1, _, _, _, _ => none
  | 2, .lift b p i, reg, layers, _ =>
    (pointBaseClosure? b p i reg layers).orElse fun _ => planarClosure? charts b p i reg layers
  | _+3, .lift b p i, reg, layers, nonempty => do
    let base ← fromStack charts b reg.1 layers.1 (by
      obtain ⟨x,hx⟩ := nonempty
      exact ⟨dropLast x,hx.1⟩)
    fixedLiftClosure? model b p i reg nonempty base

/-- A moving lift over an algebraic planar arc needs the branch producer.
Independent upper coordinates reuse its closure by the existing product theorem. -/
def requestedArc : {d : ℕ} → Code K d → Option (Code K 2)
  | 0, _ | 1, _ | 2, _ => none
  | 3, .lift b p _ => if (fixedSource p).isSome then none else
      if b.dimension == 1 then some b else none
  | _+4, .lift b p _ => if (fixedSource p).isSome then requestedArc b else none

def arcSources : {d : ℕ} → List (Multi K d) → List (Poly K 2)
  | 0, _ | 1, _ | 2, _ => []
  | 3, ps => ps
  | _+4, ps => arcSources (ComputableCAD.project ps)

def fromArcs (charts : List (CADArcDispatch.StackBoundary model)) :
    {d : ℕ} → (code : Code K d) → RegularCode model code → ContinuousLayers model code →
      (code.carrier model).Nonempty → Option (MatrixClosure model code)
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ => none
  | 3, code, reg, layers, _ => charts.findSome? fun s => s.closure? code reg layers
  | _+4, .lift b p i, reg, layers, nonempty => do
    let base ← fromArcs charts b reg.1 layers.1 (by
      obtain ⟨x,hx⟩ := nonempty
      exact ⟨dropLast x,hx.1⟩)
    fixedLiftClosure? model b p i reg nonempty base

/-- Both producers consume the existing lift geometry. A batch keeps only
proved complete closure descriptions and leaves all uncovered rows to the
original quantified route. -/
def partial? (model : RealModel K) (ps : List (Multi K n))
    (cells : Vector (ComputableCAD.Cell model n) k) (target : Prenex K n) :
    Option ((sources : Finset (Fin k)) × BoundaryLabels.Partition model cells target sources) :=
  let wanted := cells.toList.filterMap fun cell => requestedBase cell.code
  let arcWanted := cells.toList.filterMap fun cell => requestedArc cell.code
  if wanted.isEmpty && arcWanted.isEmpty then BoundaryLabels.fromLiftPartial? model cells target
  else
    let intervals := wanted.filter fun b => match b with
      | .lift .origin _ rank => rank % 2 == 0
    let charts := if intervals.isEmpty then [] else
      fromProjection model (planarSources ps) fun b => intervals.any (sameBase b)
    let arcs := if arcWanted.isEmpty then [] else
      CADArcFactory.fromProjection model (arcSources ps) fun b => arcWanted.any (CADArcDispatch.sameBase b)
    BoundaryLabels.fromMatrices? model cells target fun i =>
      let cell := cells.get i
      (BoundaryLabels.matrixClosure? cell).orElse fun _ =>
        (fromStack charts cell.code cell.regular cell.layers ⟨_,cell.sample_mem⟩).orElse fun _ =>
          fromArcs arcs cell.code cell.regular cell.layers ⟨_,cell.sample_mem⟩

end CertifiedTopology.StraightDispatch
