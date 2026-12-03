module

public import CertifiedTopology.CADArcCounts
public import CertifiedTopology.AlgebraicArcElimination
public import CertifiedTopology.StraightAlgebraicChart

@[expose] public section

namespace CertifiedTopology.CADArcCertificate
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADStacks
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

def arcSource (b : ComputableCAD.Cell model 2) : Multi K 2 :=
  match b.code with | .lift _ q _ => q

abbrev RefinedCounts (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (r : AlgebraicRoot.Root model) (reverse : Bool) {f : ℕ} (cuts : Vector (Multi K 2) f) :=
  {values : Vector ℕ f // ∃ (d : ComputableCAD.Cell model 1)
    (c : ComputableCAD.Cell model 2) (q : Poly K 1) (j : ℕ),
    c.code = Code.lift d.code q j ∧ j % 2 = 1 ∧ c.carrier ⊆ b.carrier ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ![StraightChart.atParam r.value reverse t] ∈ d.carrier) ∧
    ∀ i x, x ∈ c.carrier → values.get i =
      countBelow (sortedRoots (specialized model (stackSource b ps) x))
        (Multi.evalHom model.hom x (cuts.get i))}

/-- The eliminant supplies complete finite candidates for this implicit
arc. Counts still belong to the original lifted source and its root order.
Endpoint coefficients may themselves be algebraic. -/
structure Certificate (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (r : AlgebraicRoot.Root model) (reverse : Bool) where
  elimination : AlgebraicArcElimination.Certificate (arcSource b)
    (show Multi K 3 from stackSource b ps)
  fences : CandidateFences.System (AlgebraicField.realModel r)
    (StraightAlgebraicSource.source r (show Poly K 1 from elimination.eliminant.polynomial) reverse)
  counts : RefinedCounts b ps r reverse
    (fences.cuts.map fun (q : ℚ) => (Multi.constant (q : K) : Multi K 2))

def produceWithFences (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps)) (r : AlgebraicRoot.Root model) (reverse : Bool)
    (elimination : AlgebraicArcElimination.Certificate (arcSource b) (show Multi K 3 from stackSource b ps))
    (fences : CandidateFences.System (AlgebraicField.realModel r)
      (StraightAlgebraicSource.source r (show Poly K 1 from elimination.eliminant.polynomial) reverse)) :
    Option (Certificate b ps r reverse) := do
  let cuts := fences.cuts.map fun (q : ℚ) => (Multi.constant (q : K) : Multi K 2)
  let counts ← CADArcCounts.produce (fun c => ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ![StraightChart.atParam r.value reverse t] ∈ c.carrier) (StraightEndpoints.splitAtRoot r)
      (fun c => StraightEndpoints.atRoot? c r reverse) b ps inv cuts
  return ⟨elimination,fences,counts⟩

def produce (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps))
    (r : AlgebraicRoot.Root model) (reverse : Bool) : Option (Certificate b ps r reverse) := do
  let elimination ← AlgebraicArcElimination.produce (arcSource b) (show Multi K 3 from stackSource b ps)
  let source := StraightAlgebraicSource.source r (show Poly K 1 from elimination.eliminant.polynomial) reverse
  if nonempty : (StraightSpecialization.normalize source).2 ≠ [] then
    let fences := CandidateFences.make (AlgebraicField.realModel r) source nonempty
    produceWithFences b ps inv r reverse elimination fences
  else none

/-- Extract the uniform counts along the original branch, rather than
accepting its desired limits as an assumption. -/
theorem checked_on_path (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (r : AlgebraicRoot.Root model) (reverse : Bool) (cert : Certificate b ps r reverse)
    (a : Code K 1) (q : Poly K 1) (j : ℕ) (code : b.code = .lift a q j)
    (odd : j % 2 = 1) (path : ℝ → Fin 2 → ℝ)
    (projectionEq : ∀ t, dropLast (path t) = ![StraightChart.atParam r.value reverse t])
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ b.carrier) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, cert.counts.val.get i =
      countBelow (sortedRoots (specialized model (stackSource b ps) (path t)))
        (cert.fences.cuts.get i : ℝ) := by
  obtain ⟨d,c,s,k,cCode,kodd,contained,base,counts⟩ := cert.counts.property
  have blayers : ContinuousLayers model (.lift a q j) := code ▸ b.layers
  have sub : c.carrier ⊆ (Code.lift a q j).carrier model := by
    simpa only [ComputableCAD.Cell.carrier,← code] using contained
  have original : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ (Code.lift a q j).carrier model := by
    simpa only [ComputableCAD.Cell.carrier,← code] using germ
  have refined := CADArcGeometry.refined_germ a q j odd blayers c d s k cCode kodd sub path
    (fun t => ![StraightChart.atParam r.value reverse t]) projectionEq original base
  filter_upwards [refined] with t ht i
  simpa [Vector.get] using counts i (path t) ht

def check (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps))
    (r : AlgebraicRoot.Root model) (reverse : Bool)
    (windows : List Window) (counts : List ℕ) : Option (Certificate b ps r reverse) := do
  let cert ← produce b ps inv r reverse
  if cert.fences.roots.map AlgebraicRoot.Root.window == windows && cert.counts.val.toList == counts then
    some cert
  else none

theorem root_equation (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps))
    (r : AlgebraicRoot.Root model) (reverse : Bool) (cert : Certificate b ps r reverse)
    (a : Code K 1) (q : Poly K 1) (j : ℕ) (code : b.code = .lift a q j)
    (odd : j % 2 = 1) (t : ℝ) (point : Fin 2 → ℝ)
    (first : point 0 = StraightChart.atParam r.value reverse t)
    (member : point ∈ b.carrier) (z : ℝ)
    (heightRoot : (specialized model (stackSource b ps) point).IsRoot z) :
    StraightSpecialization.eval (AlgebraicField.realModel r)
      (StraightAlgebraicSource.source r (show Poly K 1 from cert.elimination.eliminant.polynomial) reverse) t z = 0 := by
  have curveRoot : Multi.evalHom model.hom point (arcSource b) = 0 := by
    have regular : RegularCode model (.lift a q j) := code ▸ b.regular
    have hit : point ∈ (Code.lift a q j).carrier model := by
      simpa only [ComputableCAD.Cell.carrier,← code] using member
    unfold arcSource
    rw [code]
    exact CADArcGeometry.section_root a q j odd regular point hit
  have coordinates : ![point 0,point 1] = point := by ext i; fin_cases i <;> rfl
  have sourceRoot : Multi.evalHom model.hom ![point 0,point 1,z]
      (show Multi K 3 from stackSource b ps) = 0 := by
    have combined : ![point 0,point 1,z] = Fin.snoc point z := by
      ext i; fin_cases i <;> rfl
    rw [combined,Multi.evalHom_snoc,PolynomialData.evalHom_correct]
    exact heightRoot
  have root := AlgebraicArcElimination.root model cert.elimination (point 0) (point 1) z
    (by rw [coordinates]; exact (stackSource_spec b ps inv ⟨point,member⟩).1)
    (by simpa only [coordinates] using curveRoot) sourceRoot
  rw [StraightAlgebraicSource.eval_source]
  have evaluated : Multi.evalHom model.hom ![point 0,z] cert.elimination.eliminant.polynomial =
      (specialized model (show Poly K 1 from cert.elimination.eliminant.polynomial) ![point 0]).eval z := by
    have combined : ![point 0,z] = Fin.snoc ![point 0] z := by ext i; fin_cases i <;> rfl
    rw [combined,Multi.evalHom_snoc]
    exact PolynomialData.evalHom_correct (Multi.evalHom model.hom ![point 0]) z
      (show Poly K 1 from cert.elimination.eliminant.polynomial)
  rw [evaluated,first] at root
  exact root

/-- All section limits follow from one checked count vector. The branch
is fixed by the original CAD arc, including when the eliminant has roots
from other branches or repeated/nullified components. -/
theorem assigned_limits (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (inv : b.Invariant (ComputableCAD.project ps))
    (r : AlgebraicRoot.Root model) (reverse : Bool) (cert : Certificate b ps r reverse)
    (a : Code K 1) (q : Poly K 1) (j : ℕ) (code : b.code = .lift a q j)
    (odd : j % 2 = 1) (path : ℝ → Fin 2 → ℝ)
    (projectionEq : ∀ t, dropLast (path t) = ![StraightChart.atParam r.value reverse t])
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ b.carrier)
    {m : ℕ} (roots : Fin m → ℝ → ℝ)
    (stack : ∀ᶠ t in 𝓝[>] (0 : ℝ), List.ofFn (fun i => roots i t) =
      sortedRoots (specialized model (stackSource b ps) (path t))) :
    ∀ i : Fin m, (StraightStackLimits.assign cert.counts.val i.val).holds cert.fences (roots i) := by
  have counts := checked_on_path b ps r reverse cert a q j code odd path projectionEq germ
  intro i
  apply StraightStackLimits.assigned_limit cert.fences cert.counts.val i.val (roots i) _
    (fun t => List.ofFn (fun j => roots j t)) _ _ _
  · filter_upwards [germ,stack] with t ht hs
    refine root_equation b ps inv r reverse cert a q j code odd t (path t)
      (congrArg (fun x : Fin 1 → ℝ => x 0) (projectionEq t)) ht (roots i t) ?_
    apply (mem_sortedRoots (stackSource_spec b ps inv ⟨path t,ht⟩).1 _).mp
    rw [← hs]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · filter_upwards [stack] with t ht
    rw [ht]
    exact sortedRoots_order _
  · exact Filter.Eventually.of_forall fun t => by
      refine ⟨⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩,rfl,?_⟩
      simp [List.get_eq_getElem]
  · filter_upwards [counts,stack] with t ht hs k
    rw [hs]
    exact ht k

end CertifiedTopology.CADArcCertificate
