import CertifiedTopology.GermSign
import CertifiedTopology.GermRootCount
import CertifiedTopology.StraightSpecialization
import CertifiedTopology.ShellTrace
import CertifiedTopology.StackTraceForms
import CertifiedTopology.StraightLiftCertificate
import CertifiedTopology.StraightBoundaryLabels
import CertifiedTopology.NestedGermSign

open CertifiedTopology CertifiedTopology.ExecutableIsolation
open CertifiedTopology.CylindricalData CertifiedTopology.ComputableCAD
open CertifiedTopology.GermRootCount

def checkpoint (message : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn message
  out.flush


-- Equal ordinary residues do not collapse distinct positive germ roots.
def twoGermRoots : Poly ℚ 1 :=
  (PolynomialData.X - PolynomialData.constant (Multi.coordinate 0)) *
    (PolynomialData.X - PolynomialData.constant (2 * Multi.coordinate 0))

def germFences : Vector (Multi ℚ 1) 3 := #v[0, Multi.constant (3/2 : ℚ) * Multi.coordinate 0, 3 * Multi.coordinate 0]

def testDistinct : IO Unit := do
  unless GermSign.positive ([0,0,-3,7] : List ℚ) == (-1 : SignType) do
    throw (IO.userError "wrong normalized germ sign")
  unless (GermSign.rational ([0,2] : List ℚ) [0,0,0]).isNone do
    throw (IO.userError "accepted nullified denominator")
  checkpoint "counting ε and 2ε"
  match GermRootCount.counts RealModel.rational twoGermRoots germFences with
  | none => throw (IO.userError "no positive germ chart")
  | some result =>
    unless result.val == #v[0,1,2] do
      throw (IO.userError s!"ε and 2ε lost their distinct ranks: {result.val.toList}")
  match GermRootCount.choose RealModel.rational (ComputableCAD.project [twoGermRoots]) with
  | none => throw (IO.userError "no existing positive base lift")
  | some lifted =>
    match GermRootCount.countsLifted lifted.cell [twoGermRoots] lifted.invariant germFences with
    | none => throw (IO.userError "post-lift specialization failed")
    | some checked =>
      unless checked.val == #v[0,1,2] do
        throw (IO.userError "post-lift specialization lost root ranks")
    match StraightLiftCertificate.produce lifted.cell [twoGermRoots] lifted.invariant with
    | none => throw (IO.userError "no simultaneous stack trace certificate")
    | some cert =>
      unless cert.counts.toList == [0,2] do
        throw (IO.userError "wrong shared candidate fence counts")
      let windows := cert.fences.roots.map AlgebraicRoot.Root.window
      unless (StraightLiftCertificate.check lifted.cell [twoGermRoots]
        lifted.invariant windows cert.counts.toList).isSome do
        throw (IO.userError "rejected correct shared stack certificate")
      unless (StraightLiftCertificate.check lifted.cell [twoGermRoots]
        lifted.invariant [] cert.counts.toList).isNone do
        throw (IO.userError "accepted missing stack endpoint")
      unless (StraightLiftCertificate.check lifted.cell [twoGermRoots]
        lifted.invariant windows [0,1]).isNone do
        throw (IO.userError "accepted corrupt stack count")
      let tags := StackTraceForms.tagsFromCounts cert.fences cert.counts 2
      let traces := (List.finRange 5).map fun row =>
        ([-1,0,1] : List ℚ).map fun h =>
          (StackTraceForms.rowFormula cert.fences tags row).atSample
            ((ExactPoint.origin RealModel.rational).extend (.rational h))
      unless traces == [[true,true,false], [false,true,false],
        [false,true,false], [false,true,false], [false,true,true]] do
        throw (IO.userError s!"wrong certified stack traces: {traces}")
  checkpoint "distinct infinitesimal root ranks certified"

-- The endpoint source is nullified to order two. Candidate 0 has two
-- incoming roots; candidate 2 has none; the remaining real root escapes.
def coalescingSource : Multi ℚ 2 :=
  let t := Multi.coordinate (0 : Fin 2)
  let z := Multi.coordinate (1 : Fin 2)
  t^2 * (z^2-t) * ((z-2)^2+t) * (t*z-1)

def transposedSource : Multi ℚ 2 := Multi.substitute coalescingSource
  ![Multi.coordinate 1,Multi.coordinate 0]

def finiteFences : Vector (Multi ℚ 1) 5 := #v[-1,1,Multi.constant (3/2),Multi.constant (5/2),3]

def testCoalescing : IO Unit := do
  let p := transposedSource.coefficients
  unless (StraightSpecialization.normalize p).1 == 2 do
    throw (IO.userError "nullified parameter factor was not removed")
  unless (StraightSpecialization.candidates RealModel.rational p).length == 2 do
    throw (IO.userError "missing limiting endpoint")
  let windows := (StraightSpecialization.candidates RealModel.rational p).map AlgebraicRoot.Root.window
  unless !(StraightSpecialization.checkCandidateWindows RealModel.rational p (windows.drop 1)) do
    throw (IO.userError "accepted missing endpoint")
  checkpoint "normalization and missing-endpoint rejection certified"

/-- Exercise the entire row frame after count checking: coalesced sectors
retain their endpoint, a zero-incoming candidate does not invent sections,
and rows above an escaping section have no finite trace. -/
def testRowTraces : IO Unit := do
  let p := StraightSpecialization.fromHeight coalescingSource
  if nonempty : (StraightSpecialization.normalize p).2 ≠ [] then
    let fences := CandidateFences.make RealModel.rational p nonempty
    unless fences.cuts.toList == [-1,1,3] do
      throw (IO.userError s!"unexpected candidate fences: {fences.cuts.toList}")
    -- These are independently tested descriptors, not a replacement for
    -- checking the composite source's count vector in the stress test.
    if size : fences.roots.length = 2 then
      let counts : Vector ℕ (fences.roots.length+1) := (#v[0,2,2]).cast (by omega)
      let tags := StackTraceForms.tagsFromCounts fences counts 3
      let expected := [[true,true,false,false,false], [false,true,false,false,false],
        [false,true,false,false,false], [false,true,false,false,false],
        [false,true,true,true,true], [false,false,false,false,false],
        [false,false,false,false,false]]
      let actual := (List.finRange 7).map fun row =>
        let formula := StackTraceForms.rowFormula fences tags row
        ([-1,0,1,2,3] : List ℚ).map fun h => formula.atSample
          ((ExactPoint.origin RealModel.rational).extend (.rational h))
      unless actual == expected do
        throw (IO.userError s!"wrong section/sector traces: {actual}")
    else throw (IO.userError "wrong finite candidate count")
  else throw (IO.userError "normalized source was nullified")
  checkpoint "all coalescing and escaping row descriptors checked"

def testBoundaryPartition : IO Unit := do
  let tests := Multi.coordinate 0 :: ComputableCAD.project [twoGermRoots]
  match GermRootCount.choose RealModel.rational tests with
  | none => throw (IO.userError "no incoming stack base")
  | some base =>
    have inv : base.cell.Invariant (ComputableCAD.project [twoGermRoots]) :=
      fun x hx p hp => base.invariant x hx p (List.mem_cons_of_mem _ hp)
    have coordinate : base.cell.Invariant [Multi.coordinate 0] := by
      intro x hx p hp
      obtain rfl := List.mem_singleton.mp hp
      exact base.invariant x hx _ (List.mem_cons_self)
    if positive : 0 < base.cell.sample.point 0 then
      have realPositive : 0 < base.cell.sample.value 0 := by
        simpa only [ExactPoint.value,Function.comp_apply,map_zero] using
          base.cell.sample.model.strictMono positive
      match StraightLiftCertificate.produce base.cell [twoGermRoots] inv with
      | none => throw (IO.userError "stack specialization failed")
      | some cert =>
        let batch := StraightLiftCertificate.liftedPartition base.cell [twoGermRoots] inv cert
          (GermRootCount.positive_base base.cell coordinate realPositive) base.germ
        let labels := batch.pieces.map fun piece =>
          (piece.labels.sort (· ≤ ·)).map Fin.val
        unless labels == [[0],[0,1,2,3,4],[4]] do
          throw (IO.userError s!"wrong certified boundary partition: {labels}")
        checkpoint "shared endpoint boundary partition certified"
    else throw (IO.userError "nonpositive incoming base sample")

def compositeSources : List (Poly ℚ 1) :=
  let t : Multi ℚ 1 := Multi.coordinate 0
  let z : Poly ℚ 1 := PolynomialData.X
  [PolynomialData.constant (t^2) * (z^2-PolynomialData.constant t),
    (z-2)^2+PolynomialData.constant t, PolynomialData.constant t*z-1]

def testComposite : IO Unit := do
  checkpoint "counting composite coalescing source"
  match GermRootCount.choose RealModel.rational (ComputableCAD.project compositeSources) with
  | none => throw (IO.userError "no composite base lift")
  | some base =>
    match StraightLiftCertificate.produce base.cell compositeSources base.invariant with
    | none => throw (IO.userError "no composite stack certificate")
    | some cert =>
      unless cert.fences.roots.length == 2 && cert.counts.toList == [0,2,2] do
        throw (IO.userError s!"wrong simultaneous counts: {cert.counts.toList}")
      let tags := StackTraceForms.tagsFromCounts cert.fences cert.counts 3
      let rows := (List.finRange 7).map fun row =>
        ([-1,0,1,2,3] : List ℚ).map fun h =>
          (StackTraceForms.rowFormula cert.fences tags row).atSample
            ((ExactPoint.origin RealModel.rational).extend (.rational h))
      unless rows == [[true,true,false,false,false], [false,true,false,false,false],
        [false,true,false,false,false], [false,true,false,false,false],
        [false,true,true,true,true], [false,false,false,false,false],
        [false,false,false,false,false]] do
        throw (IO.userError s!"wrong certified composite row traces: {rows}")
      let windows := cert.fences.roots.map AlgebraicRoot.Root.window
      unless (StraightLiftCertificate.check base.cell compositeSources base.invariant
        windows cert.counts.toList).isSome do
        throw (IO.userError "composite certificate rejected")
      unless (StraightLiftCertificate.check base.cell compositeSources base.invariant
        (windows.take 1) cert.counts.toList).isNone do
        throw (IO.userError "accepted omitted zero-incoming candidate")
  checkpoint "coalescing, empty candidate, and nullified endpoint certified"

def checkOriginCounts : IO Unit := do
  let cell := ComputableCAD.origin RealModel.rational
  let p : Poly ℚ 0 := PolynomialData.ofCoefficients [-1,0,1]
  let cuts : Vector (Multi ℚ 0) 3 := #v[-2,0,2]
  have inv : ∀ i, cell.Invariant (rootCountTests p (cuts.get i)) := by
    intro i x _ q _
    have same : x = cell.sample.value := Subsingleton.elim _ _
    rw [same, ComputableCAD.Cell.sign_correct]
  unless (StackBoundaryRanks.check cell p cuts inv #v[0,1,2]).isSome do
    throw (IO.userError "rejected correct root counts")
  unless (StackBoundaryRanks.check cell p cuts inv #v[0,0,2]).isNone do
    throw (IO.userError "accepted corrupt root count")
  checkpoint "wrong-root-count rejection certified"

-- All four square sides include their angular point sections.
example (C : Set ShellTrace.Space) (b : ShellTrace.Base) (z : ℝ) :
    ShellTrace.point b z ∈ closure C ↔
      ShellTrace.point b z ∈ closure (C ∩ ShellTrace.fiber b) ∨
        ∀ delta > 0, ∀ eta > 0, ShellTrace.probe C b z delta eta :=
  ShellTrace.closure_iff C b z

def main (args : List String) : IO Unit := do
  checkpoint "starting germ certificate tests"
  testDistinct
  testCoalescing
  testRowTraces
  testBoundaryPartition
  testComposite
  -- ε is smaller than every positive power of δ, with no ordinary
  -- subdivision used to separate the two scales.
  unless NestedGermSign.positive ([[0,0,0,-1],[1]] : List (List ℚ)) == (-1 : SignType) do
    throw (IO.userError "ε was not infinitesimal relative to δ³")
  unless NestedGermSign.positive ([[0,0,1],[-2]] : List (List ℚ)) == (1 : SignType) do
    throw (IO.userError "2ε was not smaller than δ²")
  unless (NestedGermSign.rational ([[1]] : List (List ℚ)) [[0],[]]).isNone do
    throw (IO.userError "accepted nested nullified denominator")
  checkpoint "nested infinitesimal scale signs certified"
  checkOriginCounts
  unless ShellTrace.checkAngularRows 1 [0,1,2] do
    throw (IO.userError "rejected complete angular sweep")
  unless !(ShellTrace.checkAngularRows 1 [0,2]) do
    throw (IO.userError "accepted omitted isolated direction")
  checkpoint "isolated-direction omission rejected"
  if args.contains "--stress" then
    -- Standalone projection remains available as a baseline. The accepted
    -- post-lift producer above reuses the supplied projection invariance.
    let result := GermRootCount.countsSources RealModel.rational compositeSources finiteFences
    unless result.isSome do throw (IO.userError "standalone composite count failed")
