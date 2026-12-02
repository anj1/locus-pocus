module

public import CertifiedTopology.StraightEndpoints

@[expose] public section

namespace CertifiedTopology.StraightChart
open Set Filter ExecutableIsolation CylindricalData ComputableCAD
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

abbrev source (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (center : K) (reverse : Bool) :=
  StraightSpecialization.fromHeight (show Multi K 2 from pullback center reverse (stackSource b ps))

/-- The candidate polynomial is expressed in distance from the endpoint.
The certified counts refer to the original stack and its original height order. -/
structure Certificate (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (center : K) (reverse : Bool) where
  fences : CandidateFences.System model (source b ps center reverse)
  counts : Vector ℕ (fences.roots.length + 1)
  checked : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, counts.get i =
    countBelow (sortedRoots (specialized model (stackSource b ps)
      ![atParam (model.hom center) reverse t])) (fences.cuts.get i : ℝ)

/-- Split the original base at the requested center and at fence crossings.
Only the normalization uses the reparametrized polynomial. Counting keeps
the source projection and separate exact root lists from the original lift. -/
def produce (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (center : K) (reverse : Bool) :
    Option (Certificate b ps center reverse) := by
  let p := source b ps center reverse
  if nonempty : (StraightSpecialization.normalize p).2 ≠ [] then
    let fences := CandidateFences.make model p nonempty
    let cuts := fences.cuts.map fun (q : ℚ) => (Multi.constant (q : K) : Multi K 1)
    let splitAt : Multi K 1 := Multi.coordinate 0 - Multi.constant center
    match GermRootCount.countsOnGerm (fun c => ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ![atParam (model.hom center) reverse t] ∈ c.carrier) splitAt
        (fun c => StraightEndpoints.atEndpoint? c center reverse) b ps inv cuts with
    | none => exact none
    | some result =>
      refine some ⟨fences,result.val,?_⟩
      obtain ⟨c,_,germ,checked⟩ := result.property
      filter_upwards [germ] with t ht i
      simpa [cuts,Vector.get] using checked i _ ht
  else exact none

/-- Check the candidate windows and the full count vector for a submitted
translated or reversed certificate, including candidates with no incoming rank. -/
def check (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (center : K) (reverse : Bool)
    (windows : List Window) (counts : List ℕ) : Option (Certificate b ps center reverse) := do
  let cert ← produce b ps inv center reverse
  if cert.fences.roots.map AlgebraicRoot.Root.window == windows && cert.counts.toList == counts then
    some cert
  else none

theorem code_row_correct (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (center : K) (reverse : Bool)
    (cert : Certificate b ps center reverse)
    (positive : ∀ t, ![atParam (model.hom center) reverse t] ∈ b.carrier → 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ![atParam (model.hom center) reverse t] ∈ b.carrier)
    {m : ℕ} (roots : Fin m → ℝ → ℝ) (stack : ∀ x, ![x] ∈ b.carrier →
      List.ofFn (fun i => roots i x) = sortedRoots (specialized model (stackSource b ps) ![x]))
    (row : Fin (2*m+1)) (z : ℝ) :
    (StackTraceForms.rowFormula cert.fences
      (StackTraceForms.tagsFromCounts cert.fences cert.counts m) row).holds model ![z] ↔
      ![model.hom center,z] ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model) := by
  apply row_of_counts b ps inv (model.hom center) reverse cert.fences cert.counts cert.checked
    _ positive germ roots stack row z
  intro t h
  rw [source,StraightSpecialization.eval_fromHeight,specialized_pullback]

/-- A whole stack's trace descriptions at one endpoint, retaining original row indices. -/
abbrev RowTraces (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1)) (center : K) :=
  (row : Fin (2 * StraightLiftCertificate.sectionCount b ps + 1)) →
    {f : CADDecision.SignFormula K 1 // ∀ z : ℝ, f.holds model ![z] ↔
      ![model.hom center,z] ∈ closure ((Code.lift b.code (stackSource b ps) row.val).carrier model)}

def traceRows (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (center : K) (reverse : Bool)
    (positive : ∀ t, ![atParam (model.hom center) reverse t] ∈ b.carrier → 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ![atParam (model.hom center) reverse t] ∈ b.carrier) :
    Option (RowTraces b ps center) := by
  if direct : center = 0 ∧ reverse = false then
    obtain ⟨rfl,rfl⟩ := direct
    match StraightLiftCertificate.produce b ps inv with
    | none => exact none
    | some cert =>
      let tags := StackTraceForms.tagsFromCounts cert.fences cert.counts (StraightLiftCertificate.sectionCount b ps)
      refine some fun row => ⟨StackTraceForms.rowFormula cert.fences tags row,?_⟩
      intro z
      obtain ⟨roots,stack⟩ := StraightLiftCertificate.exists_rankedRoots_count b ps inv
      simpa only [map_zero] using StraightLiftCertificate.code_row_correct b ps inv cert
        (by simpa [atParam] using positive) (by simpa [atParam] using germ) roots stack row z
  else
    match produce b ps inv center reverse with
    | none => exact none
    | some cert =>
      let tags := StackTraceForms.tagsFromCounts cert.fences cert.counts (StraightLiftCertificate.sectionCount b ps)
      refine some fun row => ⟨StackTraceForms.rowFormula cert.fences tags row,?_⟩
      intro z
      obtain ⟨roots,stack⟩ := StraightLiftCertificate.exists_rankedRoots_count b ps inv
      exact code_row_correct b ps inv center reverse cert positive germ roots stack row z

end CertifiedTopology.StraightChart
