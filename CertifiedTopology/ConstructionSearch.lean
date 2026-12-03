module

public import CertifiedTopology.SimplicialConstruction

@[expose] public section

namespace CertifiedTopology.SimplicialConstruction

open CADDecision ExecutableIsolation RealizationRegion

/-- Independent bounds for the finite complex, the arithmetic expressions
    in graph constraints, their Boolean combinations, and the query tree. -/
structure SearchLimits where
  vertices : ℕ
  arithmeticDepth : ℕ
  booleanDepth : ℕ
  /-- By default, derive a complete search horizon from the coefficient tests. -/
  observations : Option ℕ := none

/-- All nonempty simplices on the named vertices. -/
def simplices (v : ℕ) : List (Finset (Fin v)) :=
  ((List.finRange v).sublists.filter (fun f => !f.isEmpty)).map List.toFinset

/-- Retain maximal faces to avoid multiple presentations of the same complex. -/
def facets {v : ℕ} (fs : List (Finset (Fin v))) : Bool :=
  fs.all fun f => fs.all fun g => decide (¬ f ⊂ g)

def pairs (v : ℕ) : List (Pair v) := do
  let allFaces := simplices v
  let faces ← allFaces.sublists.filter facets
  guard ((List.finRange v).all fun i => faces.any fun f => i ∈ f)
  let boundary := allFaces.filter fun f => faces.any fun g => decide (f ⊆ g)
  let marked ← boundary.sublists.filter facets
  if h : ∀ f ∈ marked, ∃ g ∈ faces, f ⊆ g then
    return ⟨faces, marked, h⟩
  else failure

/-- Integer polynomial expressions in the joint coordinates. Arbitrary integer
    coefficients are reachable by increasing the arithmetic depth. -/
def graphPolynomials (n : ℕ) : ℕ → List (Multi ℚ n)
  | 0 => [0, 1] ++ (List.finRange n).map Multi.coordinate
  | d+1 =>
    let ps := graphPolynomials n d
    (ps ++ ps.flatMap fun a => ps.flatMap fun b => [a+b, a-b, a*b]).eraseDups

def constraints (n arithmeticDepth : ℕ) : ℕ → List (SignFormula ℚ n)
  | 0 => [.truth true]
  | d+1 =>
    let fs := constraints n arithmeticDepth d
    let atoms := (graphPolynomials n arithmeticDepth).flatMap fun q =>
      [SignFormula.atom q .below, .atom q .on, .atom q .above]
    fs ++ atoms ++ fs.map SignFormula.not ++
      fs.flatMap fun f => fs.flatMap fun g => [f.and g, f.or g]

variable {p t v : ℕ}

/-- Generate relations inside the product of the simplicial realization and
    the target fiber. Only the coupling between their coordinates is enumerated. -/
def constrained (target : Prenex ℚ (p+t)) (P : Pair v) (coupling : SignFormula ℚ (p+(v+t))) :
    Construction ℚ p t :=
  let product := productGraph P target
  { vertices := v, pair := P
    graph := match coupling with
      | .truth true => product
      | f => product.both (.matrix f)
    productImage := match coupling with
      | .truth true => some ⟨target,rfl⟩
      | _ => none }

def SearchLimits.constructions (lim : SearchLimits) (target : Prenex ℚ (p+t)) :
    List (Construction ℚ p t) := do
  let v ← List.range (lim.vertices+1)
  let P ← pairs v
  let f ← constraints (p+(v+t)) lim.arithmeticDepth lim.booleanDepth
  return constrained target P f

private theorem flatMap_count {A B : Type} (xs : List A) (ys : A → List B) (cap : ℕ)
    (bound : ∀ x ∈ xs, (ys x).length ≤ cap) : (xs.flatMap ys).length ≤ xs.length * cap := by
  rw [List.length_flatMap]
  simpa using (List.sum_le_sum (g := fun _ => cap) bound)

def polynomialCount (vars : ℕ) : ℕ → ℕ
  | 0 => 2 + vars
  | d+1 => let a := polynomialCount vars d; a + 3*a*a

theorem graphPolynomials_count {n N : ℕ} (hn : n ≤ N) (d : ℕ) :
    (graphPolynomials n d).length ≤ polynomialCount N d := by
  induction d with
  | zero => simp [graphPolynomials, polynomialCount]; omega
  | succ d ih =>
    apply (SignDetermination.eraseDups_length _).trans
    let ps := graphPolynomials n d
    change (ps ++ ps.flatMap _).length ≤ _
    rw [List.length_append]
    apply Nat.add_le_add ih
    apply (flatMap_count ps _ (ps.length * 3) (fun _ _ => flatMap_count ps _ 3 (by simp))).trans
    have h := Nat.mul_le_mul ih (Nat.mul_le_mul_right 3 ih)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

def formulaCount (polys : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => let b := formulaCount polys d; 2*b + 3*polys + 2*b*b

theorem constraints_count {n N : ℕ} (hn : n ≤ N) (a d : ℕ) :
    (constraints n a d).length ≤ formulaCount (polynomialCount N a) d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    let fs := constraints n a d
    let ps := graphPolynomials n a
    simp only [constraints, List.length_append, List.length_map, formulaCount]
    have atoms := flatMap_count ps (fun q => [SignFormula.atom q .below, .atom q .on, .atom q .above]) 3 (by simp)
    have pa := atoms.trans (Nat.mul_le_mul_right 3 (graphPolynomials_count hn a))
    have bs := flatMap_count fs (fun f => fs.flatMap fun g => [f.and g, f.or g]) (fs.length*2)
      (fun _ _ => flatMap_count fs _ 2 (by simp))
    have bf := bs.trans (Nat.mul_le_mul ih (Nat.mul_le_mul_right 2 ih))
    dsimp only [fs, ps] at pa bf
    rw [show ∀ k : ℕ, k*(k*2) = 2*k*k by intro k; ring] at bf
    omega

def pairCount (vertices : ℕ) := (2 ^ (2 ^ vertices)) ^ 2

theorem simplices_count (v : ℕ) : (simplices v).length ≤ 2^v := by
  unfold simplices
  rw [List.length_map]
  exact (List.length_filter_le ..).trans (by simp [List.length_sublists])

theorem pairs_count {v V : ℕ} (hv : v ≤ V) : (pairs v).length ≤ pairCount V := by
  let s := simplices v
  let cap := 2^(2^V)
  have n := (simplices_count v).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hv)
  have subsets (xs : List (Finset (Fin v))) (hx : xs.length ≤ 2^V) :
      (xs.sublists.filter facets).length ≤ cap :=
    (List.length_filter_le ..).trans (by rw [List.length_sublists]; exact Nat.pow_le_pow_right (by decide) hx)
  unfold pairs
  simp only [List.bind_eq_flatMap]
  apply (flatMap_count _ _ cap ?_).trans
  · exact (Nat.mul_le_mul_right cap (subsets s n)).trans_eq (by simp [cap, pairCount, pow_two])
  intro fs _
  by_cases covers : (List.finRange v).all (fun i => fs.any fun f => decide (i ∈ f)) = true
  · simp only [covers, guard, ↓reduceIte, List.pure_def, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply (flatMap_count _ _ 1 ?_).trans
    · simpa using subsets (s.filter fun f => fs.any fun g => decide (f ⊆ g)) ((List.length_filter_le ..).trans n)
    · intro ms _
      split <;> exact Nat.le_of_ble_eq_true rfl
  · simp only [guard, ite_eq_right covers]; exact Nat.zero_le _

/-- Number of candidate pairs and graph formulas visited at the supplied
    vertex and expression bounds. No coverage hypothesis enters this count. -/
def SearchLimits.candidateBound (lim : SearchLimits) (m t : ℕ) :=
  (lim.vertices+1) * (pairCount lim.vertices *
    formulaCount (polynomialCount (m+(lim.vertices+t)) lim.arithmeticDepth) lim.booleanDepth)

theorem SearchLimits.construction_count (lim : SearchLimits) (target : Prenex ℚ (p+t)) :
    (lim.constructions target).length ≤ lim.candidateBound p t := by
  let F := formulaCount (polynomialCount (p+(lim.vertices+t)) lim.arithmeticDepth) lim.booleanDepth
  unfold constructions
  simp only [List.bind_eq_flatMap]
  apply (flatMap_count _ _ (pairCount lim.vertices * F) ?_).trans
  · simp [candidateBound,F]
  intro v hv
  have hv' : v ≤ lim.vertices := by simpa using List.mem_range.mp hv
  apply (flatMap_count _ _ F ?_).trans (Nat.mul_le_mul_right F (pairs_count hv'))
  intro P _
  apply (flatMap_count _ _ 1 (by simp [List.pure_def])).trans
  simpa [F] using constraints_count (n := p+(v+t)) (N := p+(lim.vertices+t)) (by omega)
    lim.arithmeticDepth lim.booleanDepth

def SearchLimits.depth (lim : SearchLimits) (catalog : Catalog ℚ p t) : ℕ :=
  let complete := catalog.tests.eraseDups.length
  lim.observations.elim complete (min complete)

/-- Bounded synthesis from equations. The returned minimum's infeasibility
    result is relative to the generated vocabulary and observation limit. -/
def SearchLimits.generate (lim : SearchLimits) (target : Prenex ℚ (p+t))
    (testCost : Multi ℚ p → ℕ) (emitCost : Construction ℚ p t → ℕ) :=
  let catalog := derivedCatalog target (lim.constructions target) testCost emitCost
  catalog.compile RealModel.rational target (lim.depth catalog)

/-- With the automatic horizon, a covering repertoire of simplicial models
    suffices for successful synthesis in any parameter dimension. -/
theorem SearchLimits.generate_complete (lim : SearchLimits) (automatic : lim.observations = none)
    (target : Prenex ℚ (p+t)) (testCost : Multi ℚ p → ℕ) (emitCost : Construction ℚ p t → ℕ) :
    (lim.generate target testCost emitCost).result.isSome = true ↔
      ∀ a, ∃ l ∈ lim.constructions target,
        ∃ h : l.pair.realization ≃ₜ fiber RealModel.rational target a,
          IsGraph h (relation RealModel.rational l.graph a) := by
  let D := derivedCatalog target (lim.constructions target) testCost emitCost
  have he : lim.depth D = D.tests.eraseDups.length := by simp [depth, automatic]
  change (D.compile RealModel.rational target (lim.depth D)).result.isSome = true ↔ _
  rw [he]
  exact derivedCatalog_complete RealModel.rational target (lim.constructions target) testCost emitCost

/-- Query bound from the degrees of the polynomials at each projection level. -/
theorem SearchLimits.generate_height (lim : SearchLimits) (target : Prenex ℚ (p+t))
    (testCost : Multi ℚ p → ℕ) (emitCost : Construction ℚ p t → ℕ) (tree : Strategy ℚ p t)
    (found : (lim.generate target testCost emitCost).result = some tree) :
    tree.height ≤ SignDetermination.observationBound p
      ((lim.constructions target).flatMap fun l => (l.validity target).projection) := by
  let fs := (lim.constructions target).map fun l => l.validity target
  let D := derivedCatalog target (lim.constructions target) testCost emitCost
  have height := ((lim.generate target testCost emitCost).sound tree found).height_bound
  have cap : lim.depth D ≤ D.tests.eraseDups.length := by
    cases eq : lim.observations <;> simp [depth, eq]
  have bound := (height.trans cap).trans (SignDetermination.formulaTests_bound fs)
  simpa only [fs, List.flatMap_map, Function.comp_def] using bound

end CertifiedTopology.SimplicialConstruction
