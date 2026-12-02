module

public import CertifiedTopology.GermRootCount
public import CertifiedTopology.StackTraceForms

@[expose] public section

namespace CertifiedTopology.StraightLiftCertificate
open Set Filter ExecutableIsolation CylindricalData ComputableCAD
open scoped Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

/-- One producer result is shared by all sections and sectors of an
already lifted stack. Only its source list and base invariance are needed;
there is no pairwise closure computation in this certificate. -/
structure Certificate (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1)) where
  fences : CandidateFences.System model
    (StraightSpecialization.fromHeight (show Multi K 2 from stackSource b ps))
  counts : Vector ℕ (fences.roots.length+1)
  checked : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
    counts.get i = countBelow (sortedRoots (specialized model (stackSource b ps) ![t]))
      (fences.cuts.get i : ℝ)

/-- Fence isolation can be shared with measurement and certificate checking. -/
def produceWithFences (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps))
    (fences : CandidateFences.System model
      (StraightSpecialization.fromHeight (show Multi K 2 from stackSource b ps))) :
    Option (Certificate b ps) := by
  let cuts := fences.cuts.map fun (q : ℚ) => (Multi.constant (q : K) : Multi K 1)
  match GermRootCount.countsLifted b ps inv cuts with
  | none => exact none
  | some counts =>
    refine some ⟨fences,counts.val,?_⟩
    obtain ⟨c,contained,germ,checked⟩ := counts.property
    filter_upwards [germ] with t ht i
    have value := checked i ![t] ht
    simpa [cuts,Vector.get] using value

def produce (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) : Option (Certificate b ps) :=
  let p := StraightSpecialization.fromHeight (show Multi K 2 from stackSource b ps)
  if nonempty : (StraightSpecialization.normalize p).2 ≠ [] then
    produceWithFences b ps inv (CandidateFences.make model p nonempty)
  else none

/-- An untrusted producer may supply the candidate windows and the entire
count vector. Missing candidates and corrupt counts are rejected before
any row formula is accepted. -/
def check (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (windows : List Window)
    (counts : List ℕ) : Option (Certificate b ps) :=
  let p := StraightSpecialization.fromHeight (show Multi K 2 from stackSource b ps)
  if StraightSpecialization.checkCandidateWindows model p windows then
    match produce b ps inv with
    | none => none
    | some cert => if cert.counts.toList = counts then some cert else none
  else none

theorem check_counts (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1))
    (inv : b.Invariant (ComputableCAD.project ps)) (windows : List Window) (counts : List ℕ)
    (cert : Certificate b ps) (accepted : check b ps inv windows counts = some cert) :
    cert.counts.toList = counts := by
  dsimp only [check] at accepted
  split at accepted
  · split at accepted
    · contradiction
    · split at accepted
      · obtain rfl := Option.some.inj accepted
        assumption
      · contradiction
  · contradiction

/-- This theorem consumes the actual stack's root equations, order and
exhaustiveness. It derives the closure formula for each row from the
single certified count vector, without asking for any section limits. -/
theorem row_correct (b : ComputableCAD.Cell model 1) (ps : List (Poly K 1)) (cert : Certificate b ps)
    {m : ℕ} (base : Set ℝ) (positive : ∀ t ∈ base, 0 < t)
    (germ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ base)
    (roots : Fin m → ℝ → ℝ)
    (stack : ∀ᶠ t in 𝓝[>] (0 : ℝ), List.ofFn (fun i => roots i t) =
      sortedRoots (specialized model (stackSource b ps) ![t]))
    (nonzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), specialized model (stackSource b ps) ![t] ≠ 0)
    (row : Fin (2*m+1)) (height : ℝ) :
    (StackTraceForms.rowFormula cert.fences
      (StackTraceForms.tagsFromCounts cert.fences cert.counts m) row).holds model ![height] ↔
      (0,height) ∈ closure (StackTraceForms.sliceCarrier base roots (StackTraceForms.rowShape row)) := by
  apply StackTraceForms.rows_fromCounts_correct cert.fences cert.counts base positive germ roots
  · filter_upwards [stack,nonzero] with t ht hn i
    rw [StraightSpecialization.eval_fromHeight model (show Multi K 2 from stackSource b ps)]
    apply (mem_sortedRoots hn _).mp
    rw [← ht]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · filter_upwards [stack] with t ht
    rw [ht]
    exact sortedRoots_order _
  · filter_upwards [stack,cert.checked] with t ht hc i
    rw [ht]
    exact hc i

end CertifiedTopology.StraightLiftCertificate
