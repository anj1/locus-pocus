module

public import CertifiedTopology.ConstructionSearch

@[expose] public section

namespace CertifiedTopology.SimplicialConstruction

open CADDecision RealizationRegion ExecutableIsolation CylindricalData OptimalStrategy

variable {m t : ℕ}

/-- One ground-coefficient embedding, one multiplication and addition per Horner
    step. These units are operations in the exact specialization field. -/
def hornerCost : (n : ℕ) → Multi ℚ n → ℕ
  | 0, _ => 1
  | n+1, p => (p.coefficients.map fun q => hornerCost n q + 2).sum

/-- A sign observation uses a single ternary sign operation after evaluation. -/
def signCost (q : Multi ℚ m) := hornerCost m q + 1

def hornerSteps {F : Type} [Field F] (x : F) : List (F × ℕ) → F × ℕ
  | [] => (0,0)
  | (a,c)::ts =>
    let (b,d) := hornerSteps x ts
    (a + x * b, c + 2 + d)

/-- Executable metered polynomial evaluation. -/
def meteredEval {F : Type} [Field F] (φ : ℚ →+* F) :
    {n : ℕ} → (Fin n → F) → Multi ℚ n → F × ℕ
  | 0, _, q => (φ q, 1)
  | n+1, x, q => hornerSteps (x (Fin.last n))
      (q.coefficients.map (meteredEval φ (fun i => x i.castSucc)))

theorem meteredEval_correct {F : Type} [Field F] (φ : ℚ →+* F) :
    ∀ {n : ℕ} (x : Fin n → F) (q : Multi ℚ n),
      meteredEval φ x q = (Multi.evalHom φ x q, hornerCost n q)
  | 0, _, _ => rfl
  | n+1, x, q => by
    let y := fun i : Fin n => x i.castSucc
    change hornerSteps _ (q.coefficients.map (meteredEval φ y)) =
      (DensePolynomial.eval₂ (Multi.evalHom φ y) _ q.coefficients, _)
    simp only [hornerCost]
    induction q.coefficients with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, hornerSteps, ih, meteredEval_correct φ y c,
        DensePolynomial.eval₂, List.sum_cons]

/-- Prefix format in natural-number words. Lists carry their length and rational
    literals carry sign, absolute numerator and positive denominator. -/
def polynomialWords : (n : ℕ) → Multi ℚ n → List ℕ
  | 0, q => [if q.num < 0 then 1 else 0, q.num.natAbs, q.den]
  | n+1, q => q.coefficients.length :: q.coefficients.flatMap (polynomialWords n)

def matrixWords {n : ℕ} : SignFormula ℚ n → List ℕ
  | .truth b => [0,b.toNat]
  | .atom p s => [1,match s with | .below => 0 | .on => 1 | .above => 2] ++ polynomialWords n p
  | .not f => 2 :: matrixWords f
  | .and f g => 3 :: (matrixWords f ++ matrixWords g)
  | .or f g => 4 :: (matrixWords f ++ matrixWords g)
  | .rootCount p cut k => [5,k] ++ polynomialWords (n+1) p ++ polynomialWords n cut

def graphWords : {n : ℕ} → Prenex ℚ n → List ℕ
  | _, .matrix f => 0 :: matrixWords f
  | _, .exists_ f => 1 :: graphWords f
  | _, .forall_ f => 2 :: graphWords f
  | _, .and f g => 3 :: (graphWords f ++ graphWords g)
  | _, .or f g => 4 :: (graphWords f ++ graphWords g)

def polynomialSize : (n : ℕ) → Multi ℚ n → ℕ
  | 0, _ => 3
  | n+1, q => 1 + (q.coefficients.map (polynomialSize n)).sum

theorem polynomialWords_length : ∀ (n : ℕ) (q : Multi ℚ n),
    (polynomialWords n q).length = polynomialSize n q
  | 0, _ => rfl
  | n+1, q => by
    simp [polynomialWords, polynomialSize, List.length_flatMap,
      polynomialWords_length n, Nat.add_comm]

def matrixSize {n : ℕ} : SignFormula ℚ n → ℕ
  | .truth _ => 2
  | .atom p _ => 2 + polynomialSize n p
  | .not f => 1 + matrixSize f
  | .and f g | .or f g => 1 + matrixSize f + matrixSize g
  | .rootCount p cut _ => 2 + polynomialSize (n+1) p + polynomialSize n cut

theorem matrixWords_length {n : ℕ} (f : SignFormula ℚ n) : (matrixWords f).length = matrixSize f := by
  induction f <;> simp_all [matrixWords, matrixSize, polynomialWords_length] <;> try omega
  rename_i p cut k
  have h := polynomialWords_length (n+1) p
  omega

def graphSize : {n : ℕ} → Prenex ℚ n → ℕ
  | _, .matrix f => 1 + matrixSize f
  | _, .exists_ f | _, .forall_ f => 1 + graphSize f
  | _, .and f g | _, .or f g => 1 + graphSize f + graphSize g

theorem graphWords_length {n : ℕ} (f : Prenex ℚ n) : (graphWords f).length = graphSize f := by
  induction f <;> simp_all [graphWords, graphSize, matrixWords_length] <;> omega

def faceWords {v : ℕ} (fs : List (Finset (Fin v))) :=
  fs.length :: fs.flatMap fun f => f.card :: (f.sort (· ≤ ·)).map Fin.val

/-- Face and realization data for a fixed tuple. The input tuple is retained
    by reference. The first three words give parameter, vertex and target counts. -/
def Construction.words (l : Construction ℚ m t) :=
  [m,l.vertices,t] ++ faceWords l.pair.faces ++ faceWords l.pair.marked ++ graphWords l.graph

def faceCost {v : ℕ} (fs : List (Finset (Fin v))) := 1 + (fs.map fun f => 1 + f.card).sum

theorem faceWords_length {v : ℕ} (fs : List (Finset (Fin v))) : (faceWords fs).length = faceCost fs := by
  simp only [faceWords, faceCost, List.length_cons, List.length_flatMap, List.length_map,
    Finset.length_sort]
  simp [Nat.add_comm]

def emitWords (l : Construction ℚ m t) :=
  3 + faceCost l.pair.faces + faceCost l.pair.marked + graphSize l.graph

theorem Construction.words_length (l : Construction ℚ m t) : l.words.length = emitWords l := by
  simp [Construction.words, emitWords, faceWords_length, graphWords_length]; omega

/-- Both the typed complex (including its realization graph) and its word
    representation are returned. Free coefficient coordinates refer to the exact
    tuple passed to this specialization. -/
structure Emission (m t : ℕ) where
  construction : Construction ℚ m t
  parameters : ExactPoint RealModel.rational m
  words : List ℕ
  encoded : words = construction.words

def specializeMetered (a : ExactPoint RealModel.rational m) :
    Strategy ℚ m t → Option (Emission m t) × ℕ
  | .unreachable => (none,0)
  | .emit l =>
    let words := l.words
    (some ⟨l,a,words,rfl⟩,words.length)
  | .ask q lo eq hi =>
    let (z,cost) := meteredEval a.coefficients a.point q
    let (output,rest) := match side z 0 with
      | .below => specializeMetered a lo
      | .on => specializeMetered a eq
      | .above => specializeMetered a hi
    (output, cost + 1 + rest)

theorem specializeMetered_correct (a : ExactPoint RealModel.rational m) (tree : Strategy ℚ m t) :
    (specializeMetered a tree).1.map Emission.construction = specialize a tree ∧
    (specializeMetered a tree).2 = tree.runCost signCost emitWords (ordering ∘ observe a) := by
  induction tree with
  | unreachable => exact ⟨rfl,rfl⟩
  | emit l => exact ⟨rfl,l.words_length⟩
  | ask q lo eq hi il ie ih =>
    simp only [specializeMetered, meteredEval_correct, specialize, Tree.run, Tree.runCost,
      Function.comp_apply, observe, signCost]
    cases h : side (Multi.evalHom a.coefficients a.point q) 0 <;> simp only [ordering]
    · exact ⟨il.1,congrArg (_ + ·) il.2⟩
    · exact ⟨ie.1,congrArg (_ + ·) ie.2⟩
    · exact ⟨ih.1,congrArg (_ + ·) ih.2⟩

def SearchLimits.costedCatalog (limits : SearchLimits) (target : Prenex ℚ (m+t)) :=
  derivedCatalog target (limits.constructions target) signCost emitWords

def SearchLimits.compileCosted (limits : SearchLimits) (target : Prenex ℚ (m+t)) :=
  let D := limits.costedCatalog target
  D.compile RealModel.rational target (limits.depth D)

/-- The minimax phase invokes a closed CAD decision once per emptiness or
    coverage query. This count includes unsuccessful compilations. -/
theorem SearchLimits.compile_decisions (limits : SearchLimits) (target : Prenex ℚ (m+t)) :
    let D := limits.costedCatalog target
    (limits.compileCosted target).decisions ≤
      (1 + limits.candidateBound m t) * regionVisits D.tests.length (limits.depth D) := by
  let D := limits.costedCatalog target
  rw [compileCosted, Catalog.compile, synthesize_decisions]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (limits.construction_count target) 1)

theorem specializeMetered_parameters (a : ExactPoint RealModel.rational m) (tree : Strategy ℚ m t)
    (out : Emission m t) (hit : (specializeMetered a tree).1 = some out) : out.parameters = a := by
  induction tree with
  | unreachable => contradiction
  | emit l => cases hit; rfl
  | ask q lo eq hi il ie ih =>
    simp only [specializeMetered, meteredEval_correct] at hit
    split at hit <;> first | exact il hit | exact ie hit | exact ih hit

theorem pair_face_count {v : ℕ} {P : Pair v} (hp : P ∈ pairs v) :
    P.faces.length ≤ 2^v ∧ P.marked.length ≤ 2^v := by
  have bound := simplices_count v
  unfold pairs at hp
  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_filter, List.mem_sublists] at hp
  obtain ⟨fs,⟨hf,_⟩,_,_,ms,⟨hm,_⟩,hit⟩ := hp
  split at hit
  · obtain rfl : P = _ := List.mem_singleton.mp hit
    exact ⟨hf.length_le.trans bound,hm.length_le.trans ((List.length_filter_le ..).trans bound)⟩
  · contradiction

theorem faceCost_bound {v : ℕ} (fs : List (Finset (Fin v))) : faceCost fs ≤ 1 + (1+v)*fs.length := by
  unfold faceCost
  apply Nat.add_le_add_left
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have h : f.card ≤ v := (Finset.card_le_univ f).trans_eq (Fintype.card_fin v)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

def maxCharge {A : Type} (cost : A → ℕ) (xs : List A) := (xs.map cost).foldr max 0

theorem le_maxCharge {A : Type} (cost : A → ℕ) {xs : List A} {a : A} (ha : a ∈ xs) :
    cost a ≤ maxCharge cost xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)

/-- Output bound in natural-number words, including both lists of facets
    and the full realization formula. The bound is independent of the tuple. -/
def SearchLimits.wordBound (limits : SearchLimits) (target : Prenex ℚ (m+t)) :=
  5 + 2 * ((1+limits.vertices)*2^limits.vertices) +
    maxCharge (fun (l : Construction ℚ m t) => graphSize l.graph) (limits.constructions target)

private theorem constrained_charge {v : ℕ} (target : Prenex ℚ (m+t)) (P : Pair v)
    (f : SignFormula ℚ (m+(v+t))) :
    emitWords (constrained target P f) = 3 + faceCost P.faces + faceCost P.marked +
      graphSize (constrained target P f).graph := by
  cases f with
  | truth b => cases b <;> rfl
  | _ => rfl

theorem SearchLimits.emit_bound (limits : SearchLimits) (target : Prenex ℚ (m+t)) (l)
    (hl : l ∈ limits.constructions target) : emitWords l ≤ limits.wordBound target := by
  have graph := le_maxCharge (fun (l : Construction ℚ m t) => graphSize l.graph) hl
  simp only [SearchLimits.constructions, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range] at hl
  obtain ⟨v,hv,P,hp,f,_,hit⟩ := hl
  obtain rfl : l = _ := List.mem_singleton.mp hit
  have top : v ≤ limits.vertices := by omega
  obtain ⟨hf,hm⟩ := pair_face_count hp
  have base := Nat.mul_le_mul (Nat.add_le_add_left top 1) (Nat.pow_le_pow_right (by decide : 0 < 2) top)
  have face := (faceCost_bound P.faces).trans <| Nat.add_le_add_left ((Nat.mul_le_mul_left _ hf).trans base) 1
  have mark := (faceCost_bound P.marked).trans <| Nat.add_le_add_left ((Nat.mul_le_mul_left _ hm).trans base) 1
  rw [constrained_charge, wordBound]
  omega

/-- Charged exact-field operations and emitted words per specialization. -/
def SearchLimits.workBound (limits : SearchLimits) (target : Prenex ℚ (m+t)) :=
  let D := limits.costedCatalog target
  limits.depth D * maxCharge signCost D.tests + limits.wordBound target

theorem SearchLimits.specialize_costed (limits : SearchLimits) (target : Prenex ℚ (m+t))
    (best : Strategy ℚ m t) (found : (limits.compileCosted target).result = some best)
    (a : ExactPoint RealModel.rational m) :
    ∃ out, (specializeMetered a best).1 = some out ∧ out.parameters = a ∧
      (∃ h : out.construction.pair.realization ≃ₜ fiber RealModel.rational target a.value,
        IsGraph h (relation RealModel.rational out.construction.graph a.value)) ∧
      out.words.length ≤ limits.wordBound target ∧
      (specializeMetered a best).2 ≤ limits.workBound target := by
  let D := limits.costedCatalog target
  let d := limits.depth D
  let P := D.problem RealModel.rational target
  have allowed := (D.compile RealModel.rational target d).sound best found
  have cost := allowed.cost_bound (testMax := maxCharge signCost D.tests) (emitMax := limits.wordBound target)
    (fun _ hq => le_maxCharge signCost hq) (fun l hl => limits.emit_bound target l hl)
  obtain ⟨l,hit,ok⟩ := D.compile_correct RealModel.rational target d best found a
  obtain ⟨same,amount⟩ := specializeMetered_correct a best
  rw [hit] at same
  obtain ⟨out,done,rfl⟩ := Option.map_eq_some_iff.mp same
  have mem := best.run_mem allowed.uses _ hit
  exact ⟨out,done,specializeMetered_parameters a best out done,ok,
    out.encoded ▸ out.construction.words_length ▸ limits.emit_bound target _ mem,
    amount.trans_le ((best.runCost_le P _).trans cost)⟩

/-- The concrete compiler achieves the best attainable worst-case metered
    specialization cost. Correct competitors can choose any generated query
    or construction at any depth, and are charged only on actual exact inputs. -/
theorem SearchLimits.costed_minimax (limits : SearchLimits) (automatic : limits.observations = none)
    (target : Prenex ℚ (m+t)) (other : Strategy ℚ m t)
    (used : other.uses (· ∈ (limits.costedCatalog target).tests) (· ∈ limits.constructions target))
    (good : ∀ a : ExactPoint RealModel.rational m, ∃ l, specialize a other = some l ∧
      ∃ h : l.pair.realization ≃ₜ fiber RealModel.rational target a.value,
        IsGraph h (relation RealModel.rational l.graph a.value))
    (budget : ℕ) (bounded : ∀ a : ExactPoint RealModel.rational m, (specializeMetered a other).2 ≤ budget) :
    ∃ best, (limits.compileCosted target).result = some best ∧
      (∀ a : ExactPoint RealModel.rational m, (specializeMetered a best).2 ≤ budget) ∧
      ∃ worst : ExactPoint RealModel.rational m, ∀ a : ExactPoint RealModel.rational m,
        (specializeMetered a best).2 ≤ (specializeMetered worst best).2 := by
  let D := limits.costedCatalog target
  let model := RealModel.rational
  let P := D.problem model target
  have cap : limits.depth D = D.tests.eraseDups.length := by simp [depth, automatic]
  obtain ⟨best,found,cheap⟩ := D.optimal_exact model target other used (fun a => by
    obtain ⟨l,hit,h⟩ := good a
    exact ⟨l,hit,(l.validity_correct model target a.value).mpr h⟩) budget (fun a => by
      exact (specializeMetered_correct a other).2.symm.trans_le (bounded a))
  obtain ⟨worst,tight⟩ := D.attains_cost model target best found
  have upper (a : ExactPoint model m) : (specializeMetered a best).2 ≤ P.cost best :=
    (specializeMetered_correct a best).2.trans_le (best.runCost_le P _)
  refine ⟨best, ?_, fun a => (upper a).trans cheap, worst, fun a => ?_⟩
  · change (D.compile model target (limits.depth D)).result = some best
    rwa [cap]
  · exact (upper a).trans_eq (tight.symm.trans (specializeMetered_correct worst best).2.symm)

end CertifiedTopology.SimplicialConstruction
