module

public import CertifiedTopology.ComputedTopology
public import CertifiedTopology.ConstructionCost
public import CertifiedTopology.CompactRealization

@[expose] public section

namespace CertifiedTopology.ComputedInput

open ExecutableIsolation CylindricalData

/-- Distinct real roots are numbered from the smallest, starting at zero.
    Coefficients of the defining rational polynomial are in ascending order. -/
structure RootSpec where
  coefficients : List ℚ
  index : ℕ

def selectRoot {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (model : RealModel K) (input : RootSpec) : Option (AlgebraicRoot.Root model) :=
  let coefficients := List.map (Rat.cast : ℚ → K) input.coefficients
  (AlgebraicRoot.roots model (isolate model coefficients))[input.index]?

theorem selectRoot_correct {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (model : RealModel K) {input : RootSpec} {r : AlgebraicRoot.Root model}
    (h : selectRoot model input = some r) :
    (realPoly model.hom (List.map (Rat.cast : ℚ → K) input.coefficients)).IsRoot r.value := by
  unfold selectRoot at h
  exact AlgebraicRoot.roots_sound model _ (List.mem_of_getElem? h)

theorem selectRoot_value {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (model : RealModel K) (input : RootSpec) :
    (selectRoot model input).map AlgebraicRoot.Root.value =
      (sortedRoots (realPoly model.hom (List.map (Rat.cast : ℚ → K) input.coefficients)))[input.index]? := by
  let p := List.map (Rat.cast : ℚ → K) input.coefficients
  let res := isolate model p
  let rs := AlgebraicRoot.roots model res
  have sorted : rs.map AlgebraicRoot.Root.value = sortedRoots (realPoly model.hom p) := by
    have spec := res.correct
    cases e : res.roots with
    | all =>
      rw [e] at spec
      have hz : realPoly model.hom p = 0 := spec
      have empty : rs = [] := by
        unfold rs AlgebraicRoot.roots
        split <;> simp_all
      rw [hz, empty, List.map_nil]
      exact (List.eq_nil_iff_length_eq_zero.mpr (by simp [sortedRoots])).symm
    | finite ws =>
      rw [e] at spec
      apply roots_eq_sorted spec.1 (List.pairwise_map.mpr (AlgebraicRoot.roots_ordered model res))
      intro t
      rw [List.mem_map]
      exact ⟨fun ⟨a,ha,e⟩ => e ▸ AlgebraicRoot.roots_sound model res ha,
        fun h => AlgebraicRoot.roots_complete model res spec.1 h⟩
  change rs[input.index]?.map AlgebraicRoot.Root.value = (sortedRoots (realPoly model.hom p))[input.index]?
  rw [← sorted,List.getElem?_map]

theorem selectRoot_index {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (model : RealModel K) {input : RootSpec} {r : AlgebraicRoot.Root model}
    (h : selectRoot model input = some r) :
    (sortedRoots (realPoly model.hom (List.map (Rat.cast : ℚ → K) input.coefficients)))[input.index]? =
      some r.value := by
  simpa only [h, Option.map_some] using (selectRoot_value model input).symm

def coefficients : (specs : List RootSpec) → Option (ExactPoint RealModel.rational specs.length)
  | [] => some (.origin RealModel.rational)
  | s :: ss =>
    match coefficients ss with
    | none => none
    | some p => (selectRoot p.model s).map (fun r => p.extend (AlgebraicRoot.rootSample p.model r).val)

noncomputable def RootSpec.realValue (s : RootSpec) : Option ℝ :=
  (sortedRoots (realPoly (Rat.castHom ℝ) s.coefficients))[s.index]?

theorem selectRoot_realValue {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (model : RealModel K) (s : RootSpec) :
    (selectRoot model s).map AlgebraicRoot.Root.value = s.realValue := by
  have eq (cs : List ℚ) : realPoly model.hom (List.map (Rat.cast : ℚ → K) cs) =
      realPoly (Rat.castHom ℝ) cs := by
    induction cs with
    | nil => simp [realPoly, DensePolynomial.polynomial]
    | cons c cs ih =>
      rw [List.map_cons]
      change Polynomial.map model.hom (Polynomial.C (c : K) +
        Polynomial.X * DensePolynomial.polynomial (List.map (Rat.cast : ℚ → K) cs)) =
        Polynomial.map (Rat.castHom ℝ) (Polynomial.C c + Polynomial.X * DensePolynomial.polynomial cs)
      simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, map_ratCast]
      simp only [realPoly] at ih
      rw [ih]
      rfl
  unfold RootSpec.realValue
  rw [selectRoot_value, eq]

theorem coefficients_exists (specs : List RootSpec) :
    (coefficients specs).isSome = true ↔ ∀ s ∈ specs, s.realValue.isSome = true := by
  induction specs with
  | nil => simp [coefficients]
  | cons s ss ih =>
    simp only [coefficients, List.forall_mem_cons]
    cases h : coefficients ss with
    | none =>
      have hn : ¬ ∀ t ∈ ss, t.realValue.isSome = true := fun ht => by
        simpa [h] using ih.mpr ht
      simp [h, hn]
    | some p =>
      have ht := ih.mp (by simp [h])
      have eq : (selectRoot p.model s).isSome = s.realValue.isSome := by
        simpa using congrArg Option.isSome (selectRoot_realValue p.model s)
      simp only [Option.isSome_map, eq]
      exact (and_iff_left ht).symm

/-- The coefficient tower contains the selected roots in input order, with
    coordinates reversed because it adjoins the tail of the list first. -/
theorem coefficients_correct {specs : List RootSpec} {p : ExactPoint RealModel.rational specs.length}
    (h : coefficients specs = some p) (i : Fin specs.length) :
    (specs.get i).realValue = some (p.value i.rev) := by
  induction specs with
  | nil => exact i.elim0
  | cons s ss ih =>
    simp only [coefficients] at h
    split at h
    · contradiction
    · rename_i q hq
      cases hr : selectRoot q.model s with
      | none => simp [hr] at h
      | some r =>
        rw [hr, Option.map_some, Option.some.injEq] at h
        subst p
        rw [ExactPoint.value_extend]
        cases i using Fin.cases with
        | zero =>
          simpa only [List.get_cons_zero, Fin.rev_zero, Fin.snoc_last, hr, Option.map_some,
            (AlgebraicRoot.rootSample q.model r).property] using (selectRoot_realValue q.model s).symm
        | succ j =>
          rw [Fin.rev_succ, Fin.snoc_castSucc]
          exact ih hq j

structure SparseTerm (m : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  coefficient : Sum ℚ (Fin m)

def SparseTerm.polynomial {m : ℕ} (p : ExactPoint RealModel.rational m) (t : SparseTerm m) :
    Multi p.field 3 :=
  let c := t.coefficient.elim p.coefficients (p.point ∘ Fin.rev)
  Multi.constant c * (Multi.coordinate 0)^t.x * (Multi.coordinate 1)^t.y * (Multi.coordinate 2)^t.z

def sparse {m : ℕ} (p : ExactPoint RealModel.rational m) (terms : List (SparseTerm m)) : Multi p.field 3 :=
  (terms.map (SparseTerm.polynomial p)).sum

noncomputable def SparseTerm.eval {m : ℕ} (p : ExactPoint RealModel.rational m) (t : SparseTerm m)
    (a : Fin 3 → ℝ) : ℝ :=
  t.coefficient.elim Rat.cast (p.value ∘ Fin.rev) * (a 0)^t.x * (a 1)^t.y * (a 2)^t.z

noncomputable def SparseTerm.evalSpec (specs : List RootSpec) (t : SparseTerm specs.length)
    (a : Fin 3 → ℝ) : ℝ :=
  t.coefficient.elim Rat.cast (fun i => (specs.get i).realValue.getD 0) *
    (a 0)^t.x * (a 1)^t.y * (a 2)^t.z

theorem SparseTerm.eval_spec {specs : List RootSpec} {p : ExactPoint RealModel.rational specs.length}
    (h : coefficients specs = some p) (t : SparseTerm specs.length) (a : Fin 3 → ℝ) :
    t.eval p a = t.evalSpec specs a := by
  unfold SparseTerm.eval SparseTerm.evalSpec
  cases e : t.coefficient with
  | inl q => rfl
  | inr i => simp only [Sum.elim_inr, Function.comp_apply, coefficients_correct h i, Option.getD_some]

theorem SparseTerm.eval_correct {m : ℕ} (p : ExactPoint RealModel.rational m) (t : SparseTerm m)
    (a : Fin 3 → ℝ) :
    Multi.evalHom p.model.hom a (t.polynomial p) = t.eval p a := by
  simp only [SparseTerm.polynomial, SparseTerm.eval, map_mul, map_pow, Multi.eval_constant, Multi.eval_coordinate]
  congr 3
  cases t.coefficient with
  | inl q =>
    have eq := RealModel.rational.hom_eq (Rat.castHom ℝ) Rat.cast_strictMono
    exact (DFunLike.congr_fun p.compatible q).trans (DFunLike.congr_fun eq q)
  | inr i => rfl

theorem sparse_correct {m : ℕ} (p : ExactPoint RealModel.rational m)
    (terms : List (SparseTerm m)) (a : Fin 3 → ℝ) :
    Multi.evalHom p.model.hom a (sparse p terms) = (terms.map fun t => t.eval p a).sum := by
  induction terms with
  | nil => simp [sparse]
  | cons t ts ih => simpa [sparse, SparseTerm.eval_correct] using congrArg (t.eval p a + ·) ih

/-- Keep the exact input coefficients free so one strategy can cover all
    their specializations. Parameter coordinates follow the existing tower order. -/
def SparseTerm.symbolic {m : ℕ} (t : SparseTerm m) : Multi ℚ (m+3) :=
  let c := t.coefficient.elim Multi.constant (fun i => Multi.coordinate (Fin.castAdd 3 i.rev))
  let axis (j : Fin 3) : Multi ℚ (m+3) := Multi.coordinate (Fin.natAdd m j)
  c * axis 0 ^ t.x * axis 1 ^ t.y * axis 2 ^ t.z

theorem SparseTerm.symbolic_correct {m : ℕ} (p : ExactPoint RealModel.rational m)
    (t : SparseTerm m) (x : Fin 3 → ℝ) :
    Multi.evalHom RealModel.rational.hom (Fin.append p.value x) t.symbolic = t.eval p x := by
  simp only [symbolic, eval, map_mul, map_pow, Multi.eval_coordinate, Fin.append_right]
  congr 3
  cases t.coefficient with
  | inl q =>
    simp only [Sum.elim_inl, Multi.eval_constant]
    exact DFunLike.congr_fun (RealModel.rational.hom_eq (Rat.castHom ℝ) Rat.cast_strictMono) q
  | inr i => simp [Function.comp_def]

def symbolicEquations {m : ℕ} (a b : List (SparseTerm m)) : CADDecision.Prenex ℚ (m+3) :=
  .matrix (.and (.atom ((a.map SparseTerm.symbolic).sum) .on)
    (.atom ((b.map SparseTerm.symbolic).sum) .on))

theorem symbolicEquations_correct {m : ℕ} (p : ExactPoint RealModel.rational m)
    (a b : List (SparseTerm m)) (x : Fin 3 → ℝ) :
    (symbolicEquations a b).holds RealModel.rational (Fin.append p.value x) ↔
      Multi.evalHom p.model.hom x (sparse p a) = 0 ∧
      Multi.evalHom p.model.hom x (sparse p b) = 0 := by
  simp [symbolicEquations, CADDecision.Prenex.holds, CADDecision.SignFormula.holds,
    CADDecision.side_on, sparse_correct, map_list_sum, List.map_map, Function.comp_def, SparseTerm.symbolic_correct]

section Compactification

open CompactRealization RealizationRegion CADDecision

def SparseTerm.totalDegree {m : ℕ} (t : SparseTerm m) := t.x + t.y + t.z

def degreeBound {m : ℕ} : List (SparseTerm m) → ℕ
  | [] => 2
  | t :: ts => max t.totalDegree (degreeBound ts)

private theorem degreeBound_le_iff {m : ℕ} (ts : List (SparseTerm m)) (d : ℕ) :
    degreeBound ts ≤ d ↔ 2 ≤ d ∧ ∀ t ∈ ts, t.totalDegree ≤ d := by
  induction ts with
  | nil => simp [degreeBound]
  | cons t ts ih => simp [degreeBound, max_le_iff, ih, and_left_comm]

def compactDegree {m : ℕ} (a b : List (SparseTerm m)) := degreeBound (a ++ b)

theorem compactDegree_eq_two {m : ℕ} (a b : List (SparseTerm m))
    (h : ∀ t ∈ a ++ b, t.totalDegree ≤ 2) : compactDegree a b = 2 := by
  exact le_antisymm ((degreeBound_le_iff _ _).mpr ⟨le_rfl, h⟩)
    (((degreeBound_le_iff _ _).mp le_rfl).1)

def SparseTerm.homogeneous {m : ℕ} (d : ℕ) (t : SparseTerm m) : Multi ℚ (m+4) :=
  let indices := Fin.append (Fin.castAdd 4) (Fin.natAdd m ∘ Fin.castSucc (n := 3))
  t.symbolic.substitute (Multi.coordinate ∘ indices) *
    Multi.coordinate (Fin.natAdd m (Fin.last 3)) ^ (d - t.totalDegree)

private theorem homogeneous_scale {m : ℕ} (d : ℕ) (t : SparseTerm m) (hd : t.totalDegree ≤ d)
    (a : Vec m) (x : Vec 3) (u : ℝ) :
    Multi.evalHom RealModel.rational.hom (Fin.append a (Fin.snoc (fun i => u * x i) u))
      (t.homogeneous d) =
    u ^ d * Multi.evalHom RealModel.rational.hom (Fin.append a x) t.symbolic := by
  let c := t.coefficient.elim (fun r => RealModel.rational.hom r) (fun i => a i.rev)
  have term (y : Vec 3) : Multi.evalHom RealModel.rational.hom (Fin.append a y) t.symbolic =
      c * y 0 ^ t.x * y 1 ^ t.y * y 2 ^ t.z := by
    simp only [SparseTerm.symbolic, map_mul, map_pow, Multi.eval_coordinate, Fin.append_right]
    congr 3
    cases h : t.coefficient <;> simp [c, h]
  have indices : (fun i => Multi.evalHom RealModel.rational.hom
      (Fin.append a (Fin.snoc (fun i => u * x i) u)) ((Multi.coordinate ∘
        Fin.append (Fin.castAdd 4) (Fin.natAdd m ∘ Fin.castSucc (n := 3))) i)) =
      Fin.append a (fun i => u * x i) := by
    funext i
    cases i using Fin.addCases <;> simp [Function.comp_def]
  simp only [SparseTerm.homogeneous, map_mul, map_pow, Multi.substitute_correct, indices,
    Multi.eval_coordinate, Fin.append_right, Fin.snoc_last, term, mul_pow]
  have power : u ^ t.x * u ^ t.y * u ^ t.z * u ^ (d - t.totalDegree) = u ^ d := by
    simp only [← pow_add]
    exact congrArg (u ^ ·) (Nat.add_sub_of_le hd)
  rw [← power]
  ring

/-- Three polynomial equations in four spatial coordinates. The last equation
    fixes the compactifying sphere; the other two homogenize the input. -/
def compactEquations {m : ℕ} (a b : List (SparseTerm m)) : Prenex ℚ (m+4) :=
  let d := compactDegree a b
  .matrix <| .and (.atom ((a.map (SparseTerm.homogeneous d)).sum) .on)
    (.and (.atom ((b.map (SparseTerm.homogeneous d)).sum) .on)
      ((SignFormula.atom (spherePolynomial 3) .on).rename (Fin.natAdd m)))

private theorem compactEquations_iff {m : ℕ} (a b : List (SparseTerm m)) (c : Vec m) (z : Vec 4) :
    (compactEquations a b).holds RealModel.rational (Fin.append c z) ↔
    Multi.evalHom RealModel.rational.hom (Fin.append c z) ((a.map (SparseTerm.homogeneous (compactDegree a b))).sum) = 0 ∧
    Multi.evalHom RealModel.rational.hom (Fin.append c z) ((b.map (SparseTerm.homogeneous (compactDegree a b))).sum) = 0 ∧
    z ∈ sphere 3 := by
  have right : Fin.append c z ∘ Fin.natAdd m = z := by funext i; simp
  simp only [compactEquations, Prenex.holds, SignFormula.holds, SignFormula.rename_correct, right,
    side_on, spherePolynomial_correct]

private theorem homogeneous_sum_scale {m : ℕ} (d : ℕ) (ts : List (SparseTerm m))
    (hd : ∀ t ∈ ts, t.totalDegree ≤ d) (c : Vec m) (x : Vec 3) (u : ℝ) :
    Multi.evalHom RealModel.rational.hom (Fin.append c (Fin.snoc (fun i => u * x i) u))
      ((ts.map (SparseTerm.homogeneous d)).sum) =
    u ^ d * Multi.evalHom RealModel.rational.hom (Fin.append c x) ((ts.map SparseTerm.symbolic).sum) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, mul_add]
    rw [homogeneous_scale d t (hd _ (by simp)), ih (fun s hs => hd s (by simp [hs]))]

/-- Homogenization adds exactly the designated pole, for every coefficient tuple,
    including when one or both equations vanish identically. -/
theorem compactEquations_correct {m : ℕ} (a b : List (SparseTerm m)) (c : Vec m) :
    fiber RealModel.rational (compactEquations a b) c =
      compactModel (fiber RealModel.rational (symbolicEquations a b) c) := by
  let d := compactDegree a b
  have bounds := (degreeBound_le_iff (a ++ b) d).mp le_rfl
  have ba (t) (ht : t ∈ a) := bounds.2 t (List.mem_append_left b ht)
  have bb (t) (ht : t ∈ b) := bounds.2 t (List.mem_append_right a ht)
  have eq (x : Vec 3) (u : ℝ) :
      (compactEquations a b).holds RealModel.rational (Fin.append c (Fin.snoc (fun i => u * x i) u)) ↔
      (u = 0 ∨ x ∈ fiber RealModel.rational (symbolicEquations a b) c) ∧
        Fin.snoc (fun i => u * x i) u ∈ sphere 3 := by
    rw [compactEquations_iff, homogeneous_sum_scale d a ba, homogeneous_sum_scale d b bb]
    change _ ↔ (_ ∨ (symbolicEquations a b).holds _ _) ∧ _
    simp only [symbolicEquations, Prenex.holds, SignFormula.holds, side_on]
    by_cases hu : u = 0
    · simp [hu, zero_pow (show d ≠ 0 by omega)]
    · simp [hu, pow_ne_zero d hu, and_assoc]
  ext z
  change (compactEquations a b).holds _ _ ↔ _
  by_cases hz : z = 0
  · subst z
    have zeroVec : Fin.snoc (fun i => (0 : ℝ) * (0 : Vec 3) i) 0 = (0 : Vec 4) := by
      funext i
      cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply, zero_mul]
    have h0 := eq 0 0
    rw [zeroVec] at h0
    simpa [sphere, compactModel] using h0
  · rw [punctured_iff hz]
    by_cases hs : z ∈ sphere 3
    · have hu := mt (last_zero_iff hs).mp hz
      have coords : Fin.snoc (fun i => z (Fin.last 3) * decode z i) (z (Fin.last 3)) = z := by
        funext i
        cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, decode]
        field_simp [hu]
      have h := eq (decode z) (z (Fin.last 3))
      rw [coords] at h
      simpa only [hs, hu, false_or, true_and, and_true] using h
    · simp [compactEquations_iff, hs]

theorem compactEquations_compact {m : ℕ} (a b : List (SparseTerm m)) (c : Vec m) :
    IsCompact (fiber RealModel.rational (compactEquations a b) c) := by
  rw [compactEquations_correct]
  apply compactModel_compact
  have cont : Continuous (Fin.append c : Vec 3 → Vec (m+3)) := by
    apply continuous_pi
    intro i
    cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> fun_prop
  change IsClosed {x : Vec 3 | (symbolicEquations a b).holds _ (Fin.append c x)}
  simp only [symbolicEquations, Prenex.holds, SignFormula.holds, side_on, Set.ofPred_and]
  apply IsClosed.inter <;> exact isClosed_eq ((Multi.continuous_eval _ _).comp cont) continuous_const

/-- A symbolic triangulation of the compact fiber, with the inverse image of
    the pole marked in its domain. -/
structure CompactCandidate (m : ℕ) where
  vertices : ℕ
  pair : SimplicialConstruction.Pair vertices
  graph : Prenex ℚ (m+(vertices+4))

open SimplicialConstruction in
def compactCandidates {m : ℕ} (a b : List (SparseTerm m)) (limits : SearchLimits) :
    List (CompactCandidate m) := do
  let v ← List.range (limits.vertices + 1)
  let P ← pairs v
  let f ← constraints (m+(v+4)) limits.arithmeticDepth limits.booleanDepth
  let unmarked : Pair v := ⟨P.faces, [], by simp⟩
  return ⟨v, P, (productGraph unmarked (compactEquations a b)).both (.matrix f)⟩

open SimplicialConstruction in
def CompactCandidate.affine {m : ℕ} (C : CompactCandidate m) : Construction ℚ m 3 :=
  affineConstruction C.pair C.graph

open SimplicialConstruction in
def compactCatalog {m : ℕ} (a b : List (SparseTerm m)) (limits : SearchLimits)
    (testCost : Multi ℚ m → ℕ) (emitCost : Construction ℚ m 3 → ℕ) :=
  derivedCatalog (symbolicEquations a b) ((compactCandidates a b limits).map CompactCandidate.affine)
    testCost emitCost

open SimplicialConstruction in
theorem compactCatalog_complete_of_cover {m : ℕ} (a b : List (SparseTerm m)) (limits : SearchLimits)
    (testCost : Multi ℚ m → ℕ) (emitCost : Construction ℚ m 3 → ℕ)
    (cover : ∀ c : Vec m, ∃ C ∈ compactCandidates a b limits,
      ∃ h : space C.pair.faces ≃ₜ fiber RealModel.rational (compactEquations a b) c,
        (∀ u : space C.pair.faces, u.val ∈ space C.pair.marked ↔ (h u).val = 0) ∧
        IsGraph h (relation RealModel.rational C.graph c)) :
    let D := compactCatalog a b limits testCost emitCost
    (D.compile RealModel.rational (symbolicEquations a b) D.tests.eraseDups.length).result.isSome = true := by
  apply (derivedCatalog_complete ..).mpr
  intro c
  obtain ⟨C, hc, rest⟩ := cover c
  rw [compactEquations_correct] at rest
  obtain ⟨h, mark, graph⟩ := rest
  exact ⟨C.affine, List.mem_map_of_mem hc,
    affineConstruction_correct _ C.pair C.graph c _ h mark graph⟩

end Compactification

/-- Compile directly from sparse equations, with coefficient slots left symbolic. -/
def generateStrategy {m : ℕ} (a b : List (SparseTerm m))
    (limits : SimplicialConstruction.SearchLimits) (testCost : Multi ℚ m → ℕ)
    (emitCost : SimplicialConstruction.Construction ℚ m 3 → ℕ) :=
  limits.generate (symbolicEquations a b) testCost emitCost

theorem generateStrategy_correct {m : ℕ} (a b : List (SparseTerm m))
    (limits : SimplicialConstruction.SearchLimits) (testCost : Multi ℚ m → ℕ)
    (emitCost : SimplicialConstruction.Construction ℚ m 3 → ℕ)
    (tree : SimplicialConstruction.Strategy ℚ m 3)
    (found : (generateStrategy a b limits testCost emitCost).result = some tree)
    (p : ExactPoint RealModel.rational m) :
    ∃ l, SimplicialConstruction.specialize p tree = some l ∧
      ∃ h : l.pair.realization ≃ₜ
          {x : Fin 3 → ℝ | Multi.evalHom p.model.hom x (sparse p a) = 0 ∧
            Multi.evalHom p.model.hom x (sparse p b) = 0},
        RealizationRegion.IsGraph h (RealizationRegion.relation RealModel.rational l.graph p.value) := by
  let target := symbolicEquations a b
  let catalog := SimplicialConstruction.derivedCatalog target (limits.constructions target) testCost emitCost
  have h := catalog.compile_correct RealModel.rational target (limits.depth catalog) tree found p
  have eq : RealizationRegion.fiber RealModel.rational target p.value =
      {x : Fin 3 → ℝ | Multi.evalHom p.model.hom x (sparse p a) = 0 ∧
        Multi.evalHom p.model.hom x (sparse p b) = 0} :=
    Set.ext (symbolicEquations_correct p a b)
  rwa [eq] at h

open SimplicialConstruction in
/-- Compile a sparse family using exact-field operations for tests and the
    length of the complete simplicial and realization output for emission. -/
def compileSimplicial {m : ℕ} (a b : List (SparseTerm m)) (limits : SearchLimits) :=
  limits.compileCosted (symbolicEquations a b)

open RealizationRegion SimplicialConstruction in
theorem compileSimplicial_correct {m : ℕ} (a b : List (SparseTerm m)) (limits : SearchLimits)
    (tree : Strategy ℚ m 3) (found : (compileSimplicial a b limits).result = some tree)
    (p : ExactPoint RealModel.rational m) :
    ∃ out, (specializeMetered p tree).1 = some out ∧ out.parameters = p ∧
      (∃ h : out.construction.pair.realization ≃ₜ
          {x : Fin 3 → ℝ | Multi.evalHom p.model.hom x (sparse p a) = 0 ∧
            Multi.evalHom p.model.hom x (sparse p b) = 0},
        IsGraph h (relation RealModel.rational out.construction.graph out.parameters.value)) ∧
      out.words.length ≤ limits.wordBound (symbolicEquations a b) ∧
      (specializeMetered p tree).2 ≤ limits.workBound (symbolicEquations a b) := by
  obtain ⟨out,hit,params,geo,size,work⟩ := limits.specialize_costed _ tree found p
  refine ⟨out,hit,params,?_,size,work⟩
  rw [params]
  have fibers : fiber RealModel.rational (symbolicEquations a b) p.value =
      {x : Fin 3 → ℝ | Multi.evalHom p.model.hom x (sparse p a) = 0 ∧
        Multi.evalHom p.model.hom x (sparse p b) = 0} := Set.ext (symbolicEquations_correct p a b)
  rwa [fibers] at geo

def solve {m : ℕ} (p : ExactPoint RealModel.rational m) (a b : List (SparseTerm m)) :
    ComputedTopology.Intersection p.model (sparse p a) (sparse p b) :=
  ComputedTopology.solve p.model (sparse p a) (sparse p b)

def solveStrata {m : ℕ} (p : ExactPoint RealModel.rational m) (a b : List (SparseTerm m)) :
    CADDecision.Stratification p.model (ComputedTopology.zeroSetFormula (sparse p a) (sparse p b)) [] :=
  ComputedTopology.stratifyIntersection p.model (sparse p a) (sparse p b)

def rationalJson (a b : List (SparseTerm 0)) : Lean.Json :=
  (solve (.origin RealModel.rational) a b).toJson (some fun c => Lean.toJson (toString (show ℚ from c)))

end CertifiedTopology.ComputedInput
