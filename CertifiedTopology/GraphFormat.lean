module

public import CertifiedTopology.ConstructionTemplate

@[expose] public section

namespace CertifiedTopology.SimplicialConstruction

open RealizationRegion CADDecision ExecutableIsolation

/-- A presentation of a real polynomial in the spatial coordinates.
    Real literals belong to the mathematical witness for a fiber. The compiler
    enumerates only integer arithmetic in coordinates and coefficient slots. -/
inductive RealTerm (n : ℕ)
  | literal (value : ℝ)
  | coord (i : Fin n)
  | add (f g : RealTerm n)
  | sub (f g : RealTerm n)
  | mul (f g : RealTerm n)

variable {n N p k t v : ℕ}

namespace RealTerm

noncomputable def eval (x : Fin n → ℝ) : RealTerm n → ℝ
  | .literal r => r
  | .coord i => x i
  | .add f g => f.eval x + g.eval x
  | .sub f g => f.eval x - g.eval x
  | .mul f g => f.eval x * g.eval x

def literals : RealTerm n → List ℝ
  | .literal r => [r]
  | .coord _ => []
  | .add f g | .sub f g | .mul f g => f.literals ++ g.literals

def depth : RealTerm n → ℕ
  | .literal _ | .coord _ => 0
  | .add f g | .sub f g | .mul f g => max f.depth g.depth + 1

def polynomial (literal : ℝ → Multi ℚ N) (coord : Fin n → Fin N) : RealTerm n → Multi ℚ N
  | .literal r => literal r
  | .coord i => Multi.coordinate (coord i)
  | .add f g => f.polynomial literal coord + g.polynomial literal coord
  | .sub f g => f.polynomial literal coord - g.polynomial literal coord
  | .mul f g => f.polynomial literal coord * g.polynomial literal coord

theorem polynomial_correct (e : RealTerm n) (x : Fin N → ℝ) (literal : ℝ → Multi ℚ N) (coord : Fin n → Fin N)
    (assigned : ∀ r ∈ e.literals, Multi.evalHom RealModel.rational.hom x (literal r) = r) :
    Multi.evalHom RealModel.rational.hom x (e.polynomial literal coord) = e.eval (x ∘ coord) := by
  induction e with
  | literal r => exact assigned r (by simp [literals])
  | coord i => simp [polynomial, eval]
  | add f g ih jh | sub f g ih jh | mul f g ih jh =>
    simp only [polynomial, eval, map_add, map_sub, map_mul]
    rw [ih (fun r hr => assigned r (List.mem_append_left _ hr)), jh (fun r hr => assigned r (List.mem_append_right _ hr))]

theorem graphPolynomials_mono (n : ℕ) {d D : ℕ} (h : d ≤ D) :
    graphPolynomials n d ⊆ graphPolynomials n D := by
  induction h with
  | refl => rfl
  | step h ih => exact fun _ mem => List.mem_eraseDups.mpr (List.mem_append_left _ (ih mem))

theorem polynomial_mem (e : RealTerm n) (literal : ℝ → Multi ℚ N) (coord : Fin n → Fin N)
    (assigned : ∀ r ∈ e.literals, literal r ∈ graphPolynomials N 0) :
    e.polynomial literal coord ∈ graphPolynomials N e.depth := by
  induction e with
  | literal r => exact assigned r (by simp [literals])
  | coord i => simp [polynomial,depth,graphPolynomials]
  | add f g ih jh | sub f g ih jh | mul f g ih jh =>
    have left := graphPolynomials_mono N (le_max_left f.depth g.depth)
      (ih (fun r hr => assigned r (List.mem_append_left _ hr)))
    have right := graphPolynomials_mono N (le_max_right f.depth g.depth)
      (jh (fun r hr => assigned r (List.mem_append_right _ hr)))
    exact List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,left,List.mem_flatMap.mpr ⟨_,right,by simp [polynomial]⟩⟩))

end RealTerm

/-- Boolean combinations of polynomial sign tests over arbitrary real
    constants. The variables are barycentric and ambient coordinates only. -/
inductive RealGraph (n : ℕ)
  | truth (value : Bool)
  | atom (term : RealTerm n) (sign : Side)
  | not (f : RealGraph n)
  | and (f g : RealGraph n)
  | or (f g : RealGraph n)

namespace RealGraph

def holds (x : Fin n → ℝ) : RealGraph n → Prop
  | .truth b => b = true
  | .atom e s => side (e.eval x) 0 = s
  | .not f => ¬f.holds x
  | .and f g => f.holds x ∧ g.holds x
  | .or f g => f.holds x ∨ g.holds x

def literals : RealGraph n → List ℝ
  | .truth _ => []
  | .atom e _ => e.literals
  | .not f => f.literals
  | .and f g | .or f g => f.literals ++ g.literals

def arithmeticDepth : RealGraph n → ℕ
  | .truth _ => 0
  | .atom e _ => e.depth
  | .not f => f.arithmeticDepth
  | .and f g | .or f g => max f.arithmeticDepth g.arithmeticDepth

def booleanDepth : RealGraph n → ℕ
  | .truth true => 0
  | .truth false | .atom _ _ => 1
  | .not f => f.booleanDepth+1
  | .and f g | .or f g => max f.booleanDepth g.booleanDepth+1

def formula (literal : ℝ → Multi ℚ N) (coord : Fin n → Fin N) : RealGraph n → SignFormula ℚ N
  | .truth true => .truth true
  | .truth false => .not (.truth true)
  | .atom e s => .atom (e.polynomial literal coord) s
  | .not f => .not (f.formula literal coord)
  | .and f g => .and (f.formula literal coord) (g.formula literal coord)
  | .or f g => .or (f.formula literal coord) (g.formula literal coord)

theorem formula_correct (f : RealGraph n) (x : Fin N → ℝ) (lit : ℝ → Multi ℚ N) (coord : Fin n → Fin N)
    (assigned : ∀ r ∈ f.literals, Multi.evalHom RealModel.rational.hom x (lit r) = r) :
    (f.formula lit coord).holds RealModel.rational x ↔ f.holds (x ∘ coord) := by
  induction f with
  | truth b => cases b <;> simp [formula,holds,SignFormula.holds]
  | atom e s => simp [formula,holds,SignFormula.holds,e.polynomial_correct x lit coord assigned]
  | not f ih => exact not_congr (ih assigned)
  | and f g ih jh | or f g ih jh =>
    simp only [formula,holds,SignFormula.holds]
    rw [ih (fun r hr => assigned r (List.mem_append_left _ hr)), jh (fun r hr => assigned r (List.mem_append_right _ hr))]

theorem constraints_mono (n a : ℕ) {d D : ℕ} (h : d ≤ D) :
    constraints n a d ⊆ constraints n a D := by
  induction h with
  | refl => rfl
  | step h ih =>
    intro _ mem
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (ih mem)))

theorem formula_mem (f : RealGraph n) (lit : ℝ → Multi ℚ N) (coord : Fin n → Fin N) (A : ℕ)
    (ha : f.arithmeticDepth ≤ A) (allocated : ∀ r ∈ f.literals, lit r ∈ graphPolynomials N 0) :
    f.formula lit coord ∈ constraints N A f.booleanDepth := by
  induction f with
  | truth b => cases b <;> simp [formula, constraints, booleanDepth]
  | atom e s =>
    have hp := RealTerm.graphPolynomials_mono N ha (e.polynomial_mem lit coord allocated)
    apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hp,?_⟩)))
    cases s <;> simp [formula]
  | not f ih =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (ih ha allocated)))
  | and f g ih jh | or f g ih jh =>
    have left := constraints_mono N A (le_max_left f.booleanDepth g.booleanDepth)
      (ih ((le_max_left ..).trans ha) (fun r hr => allocated r (List.mem_append_left _ hr)))
    have right := constraints_mono N A (le_max_right f.booleanDepth g.booleanDepth)
      (jh ((le_max_right ..).trans ha) (fun r hr => allocated r (List.mem_append_right _ hr)))
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,left,List.mem_flatMap.mpr ⟨_,right,by simp [formula]⟩⟩)

/-- Eliminate real constants from the graph syntax by allocating auxiliary
    coordinates. No height, denominator or algebraicity assumption is needed. -/
theorem allocate (f : RealGraph n) (p k A B : ℕ)
    (slots : f.literals.length ≤ k) (arith : f.arithmeticDepth ≤ A) (boolean : f.booleanDepth ≤ B) :
    ∃ b : RealizationRegion.Point k, ∃ g ∈ constraints ((p+k)+n) A B,
      ∀ a : RealizationRegion.Point p, ∀ x : RealizationRegion.Point n,
        g.holds RealModel.rational (Fin.append (Fin.append a b) x) ↔ f.holds x := by
  classical
  let b (i : Fin k) := f.literals[i.val]?.getD 0
  have index (r) (hr : r ∈ f.literals) : ∃ i : Fin k, b i = r := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    exact ⟨⟨i.val,i.isLt.trans_le slots⟩, by simpa [b] using hi⟩
  let coord : Fin n → Fin ((p+k)+n) := Fin.natAdd (p+k)
  let lit (r : ℝ) : Multi ℚ ((p+k)+n) := if h : r ∈ f.literals then
    Multi.coordinate (Fin.castAdd n (Fin.natAdd p (index r h).choose)) else 0
  refine ⟨b,f.formula lit coord,constraints_mono _ _ boolean (f.formula_mem lit coord A arith ?_),?_⟩
  · intro r hr
    simp [lit,hr,graphPolynomials]
  · intro a x
    have eq : Fin.append (Fin.append a b) x ∘ coord = x := by funext i; simp [coord]
    rw [f.formula_correct,eq]
    intro r hr
    simpa [lit,hr] using (index r hr).choose_spec

end RealGraph


theorem simplex_list_complete {s : Finset (Fin v)} (hs : s.Nonempty) : s ∈ simplices v := by
  let face := (List.finRange v).filter (· ∈ s)
  have eq : face.toFinset = s := by ext; simp [face]
  have hn : !face.isEmpty := by
    obtain ⟨i,hi⟩ := hs
    have mem : i ∈ face := by simp [face,hi]
    cases e : face with
    | nil => simp [e] at mem
    | cons => rfl
  exact List.mem_map.mpr ⟨face,List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,hn⟩,eq⟩

private def maximalFaces (pool fs : List (Finset (Fin v))) :=
  pool.filter fun f => decide (f ∈ fs ∧ ∀ g ∈ fs, ¬ f ⊂ g)

private theorem maximalFaces_facets (pool fs : List (Finset (Fin v))) : facets (maximalFaces pool fs) = true := by
  simp only [facets,List.all_eq_true,decide_eq_true_eq,maximalFaces,List.mem_filter]
  exact fun f hf g hg => hf.2.2 g hg.2.1

private theorem maximalFaces_contains {pool fs : List (Finset (Fin v))}
    (complete : ∀ f ∈ fs, f.Nonempty → f ∈ pool) {f} (hf : f ∈ fs) (hn : f.Nonempty) :
    ∃ g ∈ maximalFaces pool fs, f ⊆ g := by
  let candidates := fs.toFinset.filter (f ⊆ ·)
  have mem {g} : g ∈ candidates ↔ g ∈ fs ∧ f ⊆ g := by simp [candidates]
  obtain ⟨g,hg,maximal⟩ := candidates.exists_max_image Finset.card ⟨f,mem.mpr ⟨hf,le_rfl⟩⟩
  obtain ⟨listed,sub⟩ := mem.mp hg
  refine ⟨g, List.mem_filter.mpr ⟨complete _ listed (hn.mono sub),decide_eq_true ?_⟩, sub⟩
  refine ⟨listed,fun h hh lt => ?_⟩
  exact (Finset.card_lt_card lt).not_ge (maximal h (mem.mpr ⟨hh,sub.trans lt.le⟩))

private theorem maximalFaces_space {pool fs : List (Finset (Fin v))}
    (complete : ∀ f ∈ fs, f.Nonempty → f ∈ pool) : space (maximalFaces pool fs) = space fs := by
  ext x
  constructor
  · rintro ⟨f,hf,hx⟩
    exact ⟨f,(of_decide_eq_true (List.mem_filter.mp hf).2).1,hx⟩
  · rintro ⟨f,hf,total,support⟩
    have hn : f.Nonempty := by
      by_contra! empty
      have h (i : Fin v) : x i = 0 := (support i).2 (by simp [empty])
      simp [h] at total
    obtain ⟨g,mem,sub⟩ := maximalFaces_contains complete hf hn
    exact ⟨g,mem,total,fun i => ⟨(support i).1, fun hi => (support i).2 (hi ∘ @sub i)⟩⟩

/-- Every presentation using its named vertices has an enumerated presentation
    in the same barycentric coordinates, including with redundant or empty faces. -/
theorem pairs_complete (P : Pair v) (used : ∀ i, ∃ f ∈ P.faces, i ∈ f) :
    ∃ Q ∈ pairs v, Q.realization = P.realization := by
  let fs := maximalFaces (simplices v) P.faces
  have full (f) (_ : f ∈ P.faces) (hn : f.Nonempty) := simplex_list_complete hn
  have enlarge {f} (hf : f ∈ P.faces) (hn : f.Nonempty) := maximalFaces_contains full hf hn
  let pool := (simplices v).filter fun f => fs.any fun g => decide (f ⊆ g)
  have boundary (f) (hf : f ∈ P.marked) (hn : f.Nonempty) : f ∈ pool := by
    obtain ⟨g,hg,sub⟩ := P.subcomplex f hf
    obtain ⟨h,hh,inc⟩ := enlarge hg (hn.mono sub)
    exact List.mem_filter.mpr ⟨simplex_list_complete hn,List.any_eq_true.mpr ⟨h,hh,decide_eq_true (sub.trans inc)⟩⟩
  let ms := maximalFaces pool P.marked
  have sub : ∀ f ∈ ms, ∃ g ∈ fs, f ⊆ g := by
    intro f hf
    have hp : f ∈ pool := (List.mem_filter.mp hf).1
    simpa using (List.mem_filter.mp hp).2
  let Q : Pair v := ⟨fs,ms,sub⟩
  have active : (List.finRange v).all (fun i => fs.any fun f => decide (i ∈ f)) = true := by
    apply List.all_eq_true.mpr
    intro i _
    obtain ⟨f,hf,hi⟩ := used i
    obtain ⟨g,hg,inc⟩ := enlarge hf ⟨i,hi⟩
    exact List.any_eq_true.mpr ⟨g,hg,decide_eq_true (inc hi)⟩
  refine ⟨Q, ?_, ?_⟩
  · unfold pairs
    simp only [List.bind_eq_flatMap,List.mem_flatMap]
    refine ⟨fs,List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,maximalFaces_facets ..⟩,(),?_,
      ms,List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,maximalFaces_facets ..⟩,?_⟩
    · simp [guard,active]
    · split
      · exact List.mem_singleton_self _
      · contradiction
  · change space fs \ space ms = _
    rw [maximalFaces_space full, maximalFaces_space boundary]
    rfl

theorem constrained_graph (target : Prenex ℚ (p+t)) (P : Pair v) (g : SignFormula ℚ (p+(v+t)))
    (a : RealizationRegion.Point p) (x : RealizationRegion.Point v) (y : RealizationRegion.Point t) :
    relation RealModel.rational (constrained target P g).graph a x y ↔
      (x ∈ P.realization ∧ y ∈ fiber RealModel.rational target a) ∧
      g.holds RealModel.rational (Fin.append a (Fin.append x y)) := by
  have prod := productGraph_correct RealModel.rational P target a x y
  have both (f : SignFormula ℚ (p+(v+t))) := (Prenex.both_correct RealModel.rational (productGraph P target)
    (.matrix f) (Fin.append a (Fin.append x y))).trans (and_congr prod Iff.rfl)
  cases g with
  | truth b =>
    cases b with
    | false => exact both _
    | true => exact prod.trans (and_iff_left rfl).symm
  | _ => exact both _

/-- A pointwise triangulation format. No data in this proposition depends
    definably on coefficients of the input polynomial family. -/
def HasTriangulation (limits : SearchLimits) (k : ℕ) (S : Set (RealizationRegion.Point t)) :=
  ∃ v ≤ limits.vertices, ∃ P : Pair v, (∀ i, ∃ f ∈ P.faces, i ∈ f) ∧ ∃ f : RealGraph (v+t),
      f.literals.length ≤ k ∧ f.arithmeticDepth ≤ limits.arithmeticDepth ∧ f.booleanDepth ≤ limits.booleanDepth ∧
      ∃ h : P.realization ≃ₜ S, ∀ x : P.realization, ∀ y ∈ S, f.holds (Fin.append x.val y) ↔ (h x).val = y

theorem template_leaf (limits : SearchLimits) (k : ℕ) (target : Prenex ℚ (p+t)) (a : RealizationRegion.Point p)
    (geometry : HasTriangulation limits k (fiber RealModel.rational target a)) :
    ∃ C ∈ limits.constructions (withAux k target), ∃ b : RealizationRegion.Point k,
      ∃ h : C.pair.realization ≃ₜ fiber RealModel.rational target a,
        IsGraph h (relation RealModel.rational C.graph (Fin.append a b)) := by
  obtain ⟨v,hv,P,used,f,slots,ha,hb,geo⟩ := geometry
  obtain ⟨Q,hQ,same⟩ := pairs_complete P used
  rw [← same] at geo
  obtain ⟨h,graph⟩ := geo
  obtain ⟨b,g,mem,correct⟩ := f.allocate p k _ _ slots ha hb
  let extended := withAux k target
  have good : IsGraph h (fun (x : RealizationRegion.Point v) (y : RealizationRegion.Point t) =>
      relation RealModel.rational (constrained extended Q g).graph (Fin.append a b) x y) := by
    intro x y
    refine (constrained_graph extended Q g (Fin.append a b) x y).trans ?_
    rw [withAux_correct, correct]
    constructor
    · rintro ⟨⟨hx,hy⟩,hg⟩
      exact ⟨⟨x,hx⟩,rfl,(graph ⟨x,hx⟩ y hy).mp hg⟩
    · rintro ⟨u,rfl,rfl⟩
      exact ⟨⟨u.property,(h u).property⟩,(graph u _ (h u).property).mpr rfl⟩
  exact ⟨constrained extended Q g,List.mem_flatMap.mpr ⟨v,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨Q,hQ,List.mem_flatMap.mpr ⟨g,mem,List.mem_singleton_self _⟩⟩⟩,b,h,good⟩

/-- Bounds on individual exact fibers suffice, even if each triangulation
    uses unrelated real constants. CAD transfers coverage to all real parameters. -/
theorem SearchLimits.compile_of_real_triangulations (limits : SearchLimits) (automatic : limits.observations = none)
    (k : ℕ) (target : Prenex ℚ (p+t))
    (geometry : ∀ a : CylindricalData.ExactPoint RealModel.rational p,
      HasTriangulation limits k (fiber RealModel.rational target a.value)) :
    (limits.compileTemplates k target).result.isSome = true := by
  let D := limits.templateCatalog k target
  have horizon : limits.depth D = D.tests.eraseDups.length := by simp [depth,automatic]
  change (D.compile RealModel.rational target (limits.depth D)).result.isSome = true
  rw [horizon]
  apply (derivedCatalog_complete ..).mpr
  intro a
  obtain ⟨sample,_,agree⟩ := D.exact_sample RealModel.rational target a
  obtain ⟨C,mem,b,ok⟩ := template_leaf limits k target sample.value (geometry sample)
  let leaf := C.bindCoefficients target
  have listed : leaf ∈ D.leaves := List.mem_map_of_mem mem
  have valid := leaf.validity_correct RealModel.rational target
  exact ⟨leaf,listed,(valid a).mp ((agree leaf listed).mpr
    ((valid sample.value).mpr (C.bindCoefficients_correct target sample.value b ok)))⟩

end CertifiedTopology.SimplicialConstruction
