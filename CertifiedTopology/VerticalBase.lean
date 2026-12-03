module

public import CertifiedTopology.VerticalRows

@[expose] public section

namespace CertifiedTopology.VerticalBase
open Set ExecutableIsolation CylindricalData ComputableCAD CADDecision CADStacks AlgebraicRoot
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

theorem singleton (a : ComputableCAD.Cell model 1) (dimension : a.code.dimension = 0)
    (x : Fin 1 → ℝ) (member : x ∈ a.carrier) : x = a.sample.value := by
  let chart := a.euclidean.some
  have same : chart ⟨x,member⟩ = chart ⟨a.sample.value,a.sample_mem⟩ := by
    ext i
    have impossible : i.val < 0 := dimension ▸ i.isLt
    omega
  exact congrArg Subtype.val (chart.injective same)

structure Data (a : ComputableCAD.Cell model 1) (b : ComputableCAD.Cell model 2) (q : Poly K 1) where
  nonzero : a.sample.fiber q ≠ 0
  fences : CandidateFences.System a.sample.model [a.sample.fiber q]
  shape : Slice (Fin fences.roots.length)
  valid : shape ∈ CADStacks.frame fences.roots.length
  carrier : ∀ point : Fin 2 → ℝ, point ∈ b.carrier ↔
    point 0 = a.sample.value 0 ∧
      Univariate.contains (mapSlice (fun i => (fences.roots.get i).value) shape) (point 1)

def produce (a : ComputableCAD.Cell model 1) (dimension : a.code.dimension = 0)
    (b : ComputableCAD.Cell model 2) (q : Poly K 1) (row : ℕ)
    (code : b.code = .lift a.code q row) : Option (Data a b q) := by
  let p := a.sample.fiber q
  if nonzero : p ≠ 0 then
    let fences := CandidateFences.make a.sample.model [p] (by simp [StraightSpecialization.normalize,nonzero])
    if bound : row < (CADStacks.frame fences.roots.length).length then
      let shape := (CADStacks.frame fences.roots.length).get ⟨row,bound⟩
      refine some ⟨nonzero,fences,shape,List.get_mem _ _,?_⟩
      have specializedEq : realPoly a.sample.model.hom p.coefficients = ComputableCAD.specialized model q a.sample.value :=
        a.sample.fiber_correct q
      have reg : RegularCode model (.lift a.code q row) := code ▸ b.regular
      have nz := (reg.2 a.sample.value a.sample_mem).1
      have candidate : StraightSpecialization.candidate [p] = p := by
        simp [StraightSpecialization.candidate,StraightSpecialization.normalize,nonzero]
      have sound (r : Root a.sample.model) (hr : r ∈ fences.roots) : (realPoly a.sample.model.hom p.coefficients).IsRoot r.value := by
        have root := fences.sound r hr
        change PolynomialData.evalHom a.sample.model.hom r.value (StraightSpecialization.candidate [p]) = 0 at root
        rw [candidate,PolynomialData.evalHom_correct] at root
        exact root
      have complete (z : ℝ) (hz : (realPoly a.sample.model.hom p.coefficients).IsRoot z) :
          ∃ r ∈ fences.roots, r.value = z := by
        apply fences.complete z
        change PolynomialData.evalHom a.sample.model.hom z (StraightSpecialization.candidate [p]) = 0
        rw [candidate,PolynomialData.evalHom_correct]
        exact hz
      have sorted : List.ofFn (fun i => (fences.roots.get i).value) =
          sortedRoots (specialized model q a.sample.value) := by
        apply roots_eq_sorted nz
        · apply List.pairwise_ofFn.mpr
          intro i j hij
          exact List.pairwise_iff_get.mp fences.ordered i j hij
        · intro z
          rw [List.mem_ofFn]
          constructor
          · rintro ⟨i,rfl⟩
            exact Eq.mp (congrArg (fun p : Polynomial ℝ => p.IsRoot (fences.roots.get i).value) specializedEq)
              (sound _ (List.get_mem _ _))
          · intro root
            obtain ⟨r,hr,eq⟩ := complete z (Eq.mp (congrArg (fun p : Polynomial ℝ => p.IsRoot z) specializedEq.symm) root)
            obtain ⟨i,rfl⟩ := List.get_of_mem hr
            exact ⟨i,eq⟩
      have stack : realStack (specialized model q a.sample.value) =
          (CADStacks.frame fences.roots.length).map (mapSlice (fun i => (fences.roots.get i).value)) := by
        rw [CADStacks.frame,slicesOf_map,Option.map_none,← List.ofFn_eq_map]
        have list : List.map (fun i => (fences.roots.get i).value) (List.finRange fences.roots.length) =
            List.ofFn (fun i => (fences.roots.get i).value) := List.ofFn_eq_map.symm
        rw [sorted,slicesOf_real,realStack]
      have rowEq : (realStack (specialized model q a.sample.value)).getD row (.sector none none) =
          mapSlice (fun i => (fences.roots.get i).value) shape := by
        rw [stack,List.getD_eq_getElem _ _ (by simpa using bound),List.getElem_map]
        rfl
      intro point
      change point ∈ b.code.carrier model ↔ _
      rw [code]
      change dropLast point ∈ a.carrier ∧ _ ↔ _
      constructor
      · rintro ⟨hx,hz⟩
        have fixed := singleton a dimension (dropLast point) hx
        have first : point 0 = a.sample.value 0 := congrArg (fun x : Fin 1 → ℝ => x 0) fixed
        refine ⟨first,?_⟩
        change Univariate.contains ((realStack (specialized model q (dropLast point))).getD row (.sector none none)) (point 1) at hz
        rw [fixed,rowEq] at hz
        exact hz
      · rintro ⟨first,hz⟩
        have fixed : dropLast point = a.sample.value := by ext i; fin_cases i; exact first
        refine ⟨fixed.symm ▸ a.sample_mem,?_⟩
        change Univariate.contains ((realStack (specialized model q (dropLast point))).getD row (.sector none none)) (point 1)
        rw [fixed,rowEq]
        exact hz
    else exact none
  else exact none

end CertifiedTopology.VerticalBase
