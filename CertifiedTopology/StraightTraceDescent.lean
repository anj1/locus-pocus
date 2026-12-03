module

public import CertifiedTopology.StackTraceForms

@[expose] public section

namespace CertifiedTopology.StraightTraceDescent

open Set ExecutableIsolation CylindricalData AlgebraicRoot ComputableCAD CADDecision CADStacks
open StraightStackLimits StackTraceGeometry

variable {K E : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {n : ℕ}
variable {emodel : RealModel E} {p : StraightSpecialization.Source E}

/-- A rational fence applies to the original height coordinate even when the
candidate roots have been isolated in a coefficient extension. -/
def heightCut (c : ℚ) (s : Side) : SignFormula K (n+1) :=
  (rationalCut c s).rename (fun _ : Fin 1 => (Fin.last n))

private theorem heightCut_correct (model : RealModel K) (c : ℚ) (s : Side) (x : Fin (n+1) → ℝ) :
    (heightCut c s).holds model x ↔ side (x (Fin.last n) - c) 0 = s := by
  rw [heightCut,SignFormula.rename_correct,rationalCut_correct]
  rfl

def equalAt (q : Poly K n) (fences : CandidateFences.System emodel p)
    (i : Fin fences.roots.length) : SignFormula K (n+1) :=
  .and (heightCut (fences.cuts.get i.castSucc) .above)
    (.and (heightCut (fences.cuts.get i.succ) .below) (rootAt q Fin.castSucc (Fin.last n)))

theorem equalAt_correct (model : RealModel K) (q : Poly K n)
    (fences : CandidateFences.System emodel p) (i : Fin fences.roots.length) (x : Fin (n+1) → ℝ)
    (eq : specialized model q (dropLast x) = (StraightSpecialization.candidate p).polynomial.map emodel.hom) :
    (equalAt q fences i).holds model x ↔ x (Fin.last n) = (fences.roots.get i).value := by
  simp only [equalAt,SignFormula.holds.eq_4,heightCut_correct,side_above,side_below,
    sub_pos,sub_neg,rootAt_correct]
  change (_ ∧ _ ∧ (specialized model q (dropLast x)).IsRoot (x (Fin.last n))) ↔ _
  rw [eq,Polynomial.IsRoot.def,← PolynomialData.evalHom_correct]
  constructor
  · rintro ⟨lo,hi,root⟩
    exact fences.unique_between i _ ⟨lo.le,hi.le⟩ root
  · intro h
    rw [h]
    exact ⟨(fences.bracket i).1,(fences.bracket i).2,fences.sound _ (List.get_mem _ _)⟩

/-- Below the lower fence the comparison is automatic. Between the fence
and the root, including the root itself, exactly i roots are strictly below. -/
def atMost (q : Poly K n) (fences : CandidateFences.System emodel p)
    (i : Fin fences.roots.length) : SignFormula K (n+1) :=
  .or (.not (heightCut (fences.cuts.get i.castSucc) .above))
    (.rootCount (SignFormula.renamePoly q Fin.castSucc) (Multi.coordinate (Fin.last n)) i.val)

omit [IsStrictOrderedRing K] in
private theorem orderedRoots (model : RealModel K) (q : Poly K n)
    (fences : CandidateFences.System emodel p) (x : Fin (n+1) → ℝ)
    (eq : specialized model q (dropLast x) = (StraightSpecialization.candidate p).polynomial.map emodel.hom) :
    fences.roots.map Root.value = sortedRoots (specialized model q (dropLast x)) := by
  apply roots_eq_sorted _ (List.pairwise_map.mpr fences.ordered)
  · intro z
    rw [eq,Polynomial.IsRoot.def,← PolynomialData.evalHom_correct,List.mem_map]
    exact ⟨fun ⟨r,hr,e⟩ => e ▸ fences.sound r hr, fences.complete z⟩
  · intro zero
    apply fences.no_candidate_below (fences.cuts.get 0 : ℝ) le_rfl
    rw [PolynomialData.evalHom_correct,← eq,zero,Polynomial.eval_zero]

private theorem atMost_correct (model : RealModel K) (q : Poly K n)
    (fences : CandidateFences.System emodel p) (i : Fin fences.roots.length) (x : Fin (n+1) → ℝ)
    (eq : specialized model q (dropLast x) = (StraightSpecialization.candidate p).polynomial.map emodel.hom) :
    (atMost q fences i).holds model x ↔ x (Fin.last n) ≤ (fences.roots.get i).value := by
  let roots := fences.roots.map Root.value
  have rank (j : Fin fences.roots.length) :
      j.val < countBelow roots (x (Fin.last n)) ↔ (fences.roots.get j).value < x (Fin.last n) := by
    have h := StackBoundaryRanks.rank_below_iff roots (List.pairwise_map.mpr fences.ordered)
      ⟨j.val, by simp [roots]⟩ (x (Fin.last n))
    simpa [roots,List.get_eq_getElem] using h
  simp only [atMost,SignFormula.holds.eq_5,SignFormula.holds.eq_3,
    SignFormula.holds.eq_6,heightCut_correct,side_above,sub_pos,not_lt,
    SignFormula.specialized_renamePoly,Multi.eval_coordinate]
  change ((x (Fin.last n) ≤ _) ∨ countBelow (sortedRoots (specialized model q (dropLast x))) (x (Fin.last n)) = i.val) ↔ _
  rw [← orderedRoots model q fences x eq]
  change _ ∨ countBelow roots (x (Fin.last n)) = i.val ↔ _
  constructor
  · rintro (h | h)
    · exact h.trans (fences.bracket i).1.le
    · exact le_of_not_gt fun gt => (Nat.lt_irrefl _) (h ▸ (rank i).mpr gt)
  · intro bound
    by_cases before : x (Fin.last n) ≤ (fences.cuts.get i.castSucc : ℝ)
    · exact Or.inl before
    apply Or.inr
    apply le_antisymm (le_of_not_gt fun gt => bound.not_gt ((rank i).mp gt))
    by_cases first : i.val = 0
    · simp [first]
    let j : Fin fences.roots.length := ⟨i.val-1,by have h := i.isLt; omega⟩
    have same : j.succ = i.castSucc := Fin.ext (by change i.val-1+1 = i.val; omega)
    have lower := (fences.bracket j).2
    rw [same] at lower
    have lt := (rank j).mpr (lower.trans (lt_of_not_ge before))
    change i.val-1 < countBelow roots (x (Fin.last n)) at lt
    omega

def lower (q : Poly K n) (fences : CandidateFences.System emodel p) :
    Limit fences.roots.length → SignFormula K (n+1)
  | .negativeInfinity => .truth true
  | .finite i => .or (.not (atMost q fences i)) (equalAt q fences i)
  | .positiveInfinity => .truth false

def upper (q : Poly K n) (fences : CandidateFences.System emodel p) :
    Limit fences.roots.length → SignFormula K (n+1)
  | .negativeInfinity => .truth false
  | .finite i => atMost q fences i
  | .positiveInfinity => .truth true

def sectionAt (q : Poly K n) (fences : CandidateFences.System emodel p) :
    Limit fences.roots.length → SignFormula K (n+1)
  | .finite i => equalAt q fences i
  | _ => .truth false

/-- A row formula over K for an endpoint specialized over E. Each finite
limit uses its own rational fences and the symbolic endpoint polynomial.
The formula size per limit is independent of its rank or multiplicity. -/
def rowFormula {m : ℕ} (q : Poly K n) (fences : CandidateFences.System emodel p)
    (tags : Vector (Limit fences.roots.length) m) (row : Fin (2*m+1)) : SignFormula K (n+1) :=
  match StackTraceForms.rowShape row with
  | .sectionAt i => sectionAt q fences (tags.get i)
  | .sector lo hi => .and (lower q fences (lo.elim .negativeInfinity tags.get))
      (upper q fences (hi.elim .positiveInfinity tags.get))

theorem rowFormula_correct {m : ℕ} (model : RealModel K) (q : Poly K n)
    (fences : CandidateFences.System emodel p) (tags : Vector (Limit fences.roots.length) m)
    (row : Fin (2*m+1)) (x : Fin (n+1) → ℝ)
    (eq : specialized model q (dropLast x) = (StraightSpecialization.candidate p).polynomial.map emodel.hom) :
    (rowFormula q fences tags row).holds model x ↔
      (StackTraceForms.rowFormula fences tags row).holds emodel ![x (Fin.last n)] := by
  have lo (t : Limit fences.roots.length) :
      (lower q fences t).holds model x ↔ (End.ofLimit fences t).below (x (Fin.last n)) := by
    cases t <;> simp [lower,End.ofLimit,End.below,SignFormula.holds,
      atMost_correct model q fences _ x eq,equalAt_correct model q fences _ x eq]
    exact (or_congr_right eq_comm).trans le_iff_lt_or_eq.symm
  have hi (t : Limit fences.roots.length) :
      (upper q fences t).holds model x ↔ (End.ofLimit fences t).above (x (Fin.last n)) := by
    cases t <;> simp [upper,End.ofLimit,End.above,SignFormula.holds,atMost_correct model q fences _ x eq]
  cases shape : StackTraceForms.rowShape row with
  | sectionAt i =>
    simp only [rowFormula,StackTraceForms.rowFormula,shape,StackTraceForms.sliceFormula]
    cases h : tags.get i <;> simp [sectionAt,StackTraceForms.sectionFormula,SignFormula.holds,
      equalAt_correct model q fences _ x eq,isolatedCut_correct,side_on,sub_eq_zero]
  | sector l u =>
    simp only [rowFormula,StackTraceForms.rowFormula,shape,StackTraceForms.sliceFormula,
      SignFormula.holds.eq_4,StackTraceForms.sector_correct,lo,hi]

end CertifiedTopology.StraightTraceDescent
