module

public import CertifiedTopology.StraightLiftGeometry
public import CertifiedTopology.BoundaryLabels

@[expose] public section

namespace CertifiedTopology.StraightLiftCertificate
open Set Filter ExecutableIsolation CylindricalData CADDecision ComputableCAD CADStacks
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

def endpointFiber : Prenex K 2 := .matrix (.atom (Multi.coordinate 0) .on)

theorem endpointFiber_correct (x : Fin 2 → ℝ) :
    x ∈ (endpointFiber (K := K)).carrier model ↔ x 0 = 0 := by
  simp [endpointFiber,Prenex.carrier,Prenex.holds,SignFormula.holds,Multi.eval_coordinate,side_on]

/-- Turn one stack certificate into a checked partition of the entire
endpoint fiber. Row selection can discard cells outside the input formula;
all remaining source labels are answered together. -/
def partition (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (cert : Certificate b ps)
    {k : ℕ} (cells : Vector (ComputableCAD.Cell model 2) k)
    (rows : Fin k → Fin (2*sectionCount b ps+1))
    (codes : ∀ i, (cells.get i).code = .lift b.code (stackSource b ps) (rows i).val)
    (positive : ∀ t, ![t] ∈ b.carrier → 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ![t] ∈ b.carrier) :
    BoundaryLabels.Partition model cells endpointFiber Finset.univ := by
  let tags := StackTraceForms.tagsFromCounts cert.fences cert.counts (sectionCount b ps)
  let forms := Vector.ofFn fun i =>
    (StackTraceForms.rowFormula cert.fences tags (rows i)).rename (fun _ : Fin 1 => (1 : Fin 2))
  have get (i : Fin k) : forms.get i =
      (StackTraceForms.rowFormula cert.fences tags (rows i)).rename (fun _ : Fin 1 => (1 : Fin 2)) := by
    simp [forms,Vector.get]
    rfl
  apply BoundaryLabels.onBoundary model cells endpointFiber Finset.univ forms
  · intro i _ x hx
    have zero := (endpointFiber_correct x).mp hx
    have point : x = ![0,x 1] := by ext j; fin_cases j <;> simp [zero]
    have height : x ∘ (fun _ : Fin 1 => (1 : Fin 2)) = ![x 1] := by ext j; fin_cases j; rfl
    rw [get,SignFormula.rename_correct,height]
    obtain ⟨roots,stack⟩ := exists_rankedRoots_count b ps inv
    have trace := code_row_correct b ps inv cert positive germ roots stack (rows i) (x 1)
    have cell : (cells.get i).carrier =
        (Code.lift b.code (stackSource b ps) (rows i).val).carrier model := by
      change (cells.get i).code.carrier model = _
      rw [codes]
    rw [cell,point]
    exact trace
  · intro i _
    apply disjoint_left.mpr
    intro x hx member
    have zero := (endpointFiber_correct x).mp hx
    change x ∈ (cells.get i).code.carrier model at member
    rw [codes] at member
    have down : dropLast x = ![x 0] := by ext j; fin_cases j; rfl
    have base : ![x 0] ∈ b.carrier := down ▸ member.1
    exact (positive (x 0) base).ne' zero

/-- The public lift rows are the same ranked frame used by the trace
checker. Their exact samples are reused when materializing labels. -/
theorem lift_length (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) :
    (ComputableCAD.lift b ps inv).cells.length = 2*sectionCount b ps+1 := by
  change (rowCells b (stackSource b ps) (liftSamples b ps) (lift_valid b ps inv).choose).length = _
  rw [rowCells,List.length_ofFn]
  unfold liftSamples
  have samples := (AlgebraicRoot.stackSamples b.sample.model none
    (AlgebraicRoot.unionRoots b.sample.model (ps.dedup.map fun f => (b.sample.fiber f).coefficients))
    (List.pairwise_map.mp (AlgebraicRoot.unionRoots_spec _ _).1) (by simp)).property.length_eq
  simpa only [← CADStacks.slicesOf_real,slicesOf_length,List.length_map,sectionCount] using samples

def liftedPartition (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (cert : Certificate b ps)
    (positive : ∀ t, ![t] ∈ b.carrier → 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ![t] ∈ b.carrier) :
    BoundaryLabels.Partition model (ComputableCAD.lift b ps inv).cells.toArray.toVector
      endpointFiber Finset.univ := by
  let cells := (ComputableCAD.lift b ps inv).cells.toArray.toVector
  let rows (i : Fin (ComputableCAD.lift b ps inv).cells.length) : Fin (2*sectionCount b ps+1) :=
    Fin.cast (lift_length b ps inv) i
  apply partition b ps inv cert cells rows _ positive germ
  intro i
  change ((rowCells b (stackSource b ps) (liftSamples b ps) (lift_valid b ps inv).choose).get
    ⟨i.val,by simpa only [ComputableCAD.lift,List.size_toArray] using i.isLt⟩).code = _
  unfold rowCells
  rw [List.get_eq_getElem,List.getElem_ofFn]
  rfl

end CertifiedTopology.StraightLiftCertificate
