module

public import CertifiedTopology.FixedBaseGerm
public import CertifiedTopology.SliceGerm

@[expose] public section

namespace CertifiedTopology.VerticalGerm
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks AlgebraicRoot
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

theorem fixedRow_spec (model : RealModel K) (p : PolynomialData K)
    (nonzero : realPoly model.hom p.coefficients ≠ 0) (i : ℕ) :
    mapSlice Root.value (fixedRow model p i) =
      (realStack (realPoly model.hom p.coefficients)).getD i (.sector none none) := by
  let rs := AlgebraicRoot.roots model (isolate model p.coefficients)
  have sorted : rs.map Root.value = sortedRoots (realPoly model.hom p.coefficients) := by
    apply roots_eq_sorted nonzero (List.pairwise_map.mpr (AlgebraicRoot.roots_ordered _ _))
    intro z
    rw [List.mem_map]
    exact ⟨fun ⟨r,hr,eq⟩ => eq ▸ AlgebraicRoot.roots_sound model _ hr,
      fun hz => AlgebraicRoot.roots_complete model _ nonzero hz⟩
  rw [realStack,← slicesOf_real,← sorted]
  have eq := CADStacks.slicesOf_map (Root.value (model := model)) none rs
  simp only [Option.map_none] at eq
  change mapSlice Root.value ((slicesOf none rs).getD i (.sector none none)) = _
  rw [← eq]
  exact (List.getD_map (CADStacks.slicesOf none rs) (.sector none none) (n := i)
    (mapSlice Root.value)).symm

noncomputable def path (e : ExactPoint model 2) (reverse : Bool) (t : ℝ) : Fin 2 → ℝ :=
  ![e.value 0,StraightChart.atParam (e.value 1) reverse t]

/-- Recognize vertical germs after fixing the first coordinate exactly.
The y-polynomial is specialized in the endpoint's coefficient field, so
algebraic endpoints require no rational-radius approximation. -/
def recognize (e : ExactPoint model 2) (reverse : Bool) (c : ComputableCAD.Cell model 2) :
    Option (PLift (∀ᶠ t in 𝓝[>] (0 : ℝ), path e reverse t ∈ c.carrier)) := by
  cases code : c.code with
  | lift base q row =>
    cases base with
    | lift origin p j =>
      cases origin
      let sample := FixedBaseGerm.firstSample e
      if accepted : (univariateCell model p j).atSample sample = true then
        let fixed := sample.fiber q
        let slice := fixedRow e.model fixed row
        match SliceGerm.recognize e.model slice (e.point 1) reverse with
        | none => exact none
        | some germ =>
          refine some ⟨?_⟩
          have regular : RegularCode model (.lift (.lift .origin p j) q row) := code ▸ c.regular
          have value : sample.value = ![e.value 0] := by ext i; fin_cases i; rfl
          have first : ![e.value 0] ∈ (Code.lift .origin p j).carrier model := by
            have formula := (SignFormula.atSample_correct _ _).mp accepted
            rw [value] at formula
            exact (univariateCell_correct model p j _ (regular.1.2 Fin.elim0 (mem_univ _)).1).mp formula
          have specialized : realPoly e.model.hom fixed.coefficients =
              ComputableCAD.specialized model q ![e.value 0] := by
            change realPoly sample.model.hom (sample.fiber q).coefficients = _
            rw [sample.fiber_correct,value]
          have nonzero := (regular.2 ![e.value 0] first).1
          have rowEq := fixedRow_spec e.model fixed (specialized.symm ▸ nonzero) row
          rw [specialized] at rowEq
          filter_upwards [germ.down] with t ht
          change path e reverse t ∈ c.code.carrier model
          rw [code]
          change ![e.value 0] ∈ (Code.lift .origin p j).carrier model ∧ _
          refine ⟨first,?_⟩
          change Univariate.contains
            ((realStack (ComputableCAD.specialized model q ![e.value 0])).getD row (.sector none none))
            (StraightChart.atParam (e.value 1) reverse t)
          rw [← rowEq]
          exact ht
      else exact none

/-- Certified straight specialization along a vertical CAD arc. The generic
post-lift counting pass retains the original sources and their ordering. -/
structure Certificate (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (endpoint : ExactPoint model 2) (reverse : Bool) where
  fences : CandidateFences.System endpoint.model (FixedBaseGerm.source endpoint (stackSource b ps) reverse)
  counts : Vector ℕ (fences.roots.length+1)
  checked : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, counts.get i =
    countBelow (sortedRoots (specialized model (stackSource b ps) (path endpoint reverse t)))
      (fences.cuts.get i : ℝ)

def produce (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps)) (endpoint : ExactPoint model 2) (reverse : Bool) :
    Option (Certificate b ps endpoint reverse) := by
  let source := FixedBaseGerm.source endpoint (stackSource b ps) reverse
  if nonempty : (StraightSpecialization.normalize source).2 ≠ [] then
    let fences := CandidateFences.make endpoint.model source nonempty
    let cuts := fences.cuts.map fun (q : ℚ) => (Multi.constant (q : K) : Multi K 2)
    match GermRootCount.countsOnGerm (fun c => ∀ᶠ t in 𝓝[>] (0 : ℝ), path endpoint reverse t ∈ c.carrier)
        (Multi.coordinate 0) (recognize endpoint reverse) b ps inv cuts with
    | none => exact none
    | some result =>
      refine some ⟨fences,result.val,?_⟩
      obtain ⟨c,_,germ,counts⟩ := result.property
      filter_upwards [germ] with t ht i
      simpa [cuts,Vector.get] using counts i _ ht
  else exact none

def check (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps)) (endpoint : ExactPoint model 2) (reverse : Bool)
    (windows : List Window) (counts : List ℕ) : Option (Certificate b ps endpoint reverse) := do
  let cert ← produce b ps inv endpoint reverse
  if cert.fences.roots.map Root.window == windows && cert.counts.toList == counts then some cert else none

end CertifiedTopology.VerticalGerm
