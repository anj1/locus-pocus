module

public import CertifiedTopology.ConstructionCost
public import CertifiedTopology.DefinableChoice

@[expose] public section

namespace CertifiedTopology.SimplicialConstruction

open RealizationRegion CADDecision ExecutableIsolation

variable {p t k v : ℕ}

/-- Introduce free auxiliary graph coefficients without changing the target
    equations. Their slots follow the input coefficients in cylindrical order. -/
def withAux (k : ℕ) (target : Prenex ℚ (p+t)) : Prenex ℚ ((p+k)+t) :=
  target.rename (Fin.append (Fin.castAdd t ∘ Fin.castAdd k) (Fin.natAdd (p+k)))

private theorem comp_append {A B : Type} {i j : ℕ} (f : A → B) (a : Fin i → A) (b : Fin j → A) :
    f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b) := by
  funext k
  cases k using Fin.addCases <;> simp

theorem withAux_correct (target : Prenex ℚ (p+t)) (a : RealizationRegion.Point p) (b : RealizationRegion.Point k) :
    fiber RealModel.rational (withAux k target) (Fin.append a b) = fiber RealModel.rational target a := by
  ext x
  simp only [fiber, Set.mem_ofPred_eq, withAux, Prenex.rename_correct, comp_append]
  simp [Function.comp_def]

/-- Bind the chosen tuple outside the graph relation. Every source point on
    the same fiber uses the same coefficients. -/
def bindAux (selected : Prenex ℚ (p+k)) (g : Prenex ℚ ((p+k)+(v+t))) : Prenex ℚ (p+(v+t)) :=
  let a := Fin.castAdd k ∘ Fin.castAdd (v+t)
  let b := Fin.natAdd (p+(v+t))
  let xy := Fin.castAdd k ∘ Fin.natAdd p
  existsVector (p+(v+t)) k ((selected.rename (Fin.append a b)).both
    (g.rename (Fin.append (Fin.append a b) xy)))

theorem bindAux_correct (s : Prenex ℚ (p+k)) (g : Prenex ℚ ((p+k)+(v+t)))
    (a : RealizationRegion.Point p) (x : RealizationRegion.Point v) (y : RealizationRegion.Point t) :
    relation RealModel.rational (bindAux s g) a x y ↔
    ∃ b ∈ fiber RealModel.rational s a, relation RealModel.rational g (Fin.append a b) x y := by
  simp only [relation, bindAux, existsVector_correct, Prenex.both_correct, Prenex.rename_correct, comp_append]
  simp [fiber,Function.comp_def]

def Construction.bindCoefficients (target : Prenex ℚ (p+t)) (C : Construction ℚ (p+k) t) :
    Construction ℚ p t where
  vertices := C.vertices
  pair := C.pair
  graph := bindAux (DefinableChoice.select RealModel.rational p k (C.validity (withAux k target))) C.graph

theorem Construction.bindCoefficients_correct (target : Prenex ℚ (p+t)) (C : Construction ℚ (p+k) t)
    (a : RealizationRegion.Point p) (b : RealizationRegion.Point k)
    (valid : ∃ h : C.pair.realization ≃ₜ fiber RealModel.rational target a,
      IsGraph h (relation RealModel.rational C.graph (Fin.append a b))) :
    ∃ h : C.pair.realization ≃ₜ fiber RealModel.rational target a,
      IsGraph h (relation RealModel.rational (C.bindCoefficients target).graph a) := by
  let model := RealModel.rational
  let f := C.validity (withAux k target)
  let chosen := DefinableChoice.select model p k f
  have ok (w : RealizationRegion.Point k) : w ∈ fiber model f a ↔
      ∃ h : C.pair.realization ≃ₜ fiber model target a, IsGraph h (relation model C.graph (Fin.append a w)) := by
    change (C.validity (withAux k target)).holds model _ ↔ _
    rw [C.validity_correct, withAux_correct]
  obtain ⟨sub,uniq,inh⟩ := DefinableChoice.select_correct model a k f
  obtain ⟨w,hw⟩ := inh.mpr ⟨b,(ok b).mpr valid⟩
  obtain ⟨h,graph⟩ := (ok w).mp (sub hw)
  refine ⟨h, fun x y => ?_⟩
  change relation model (bindAux chosen C.graph) a x y ↔ _
  rw [bindAux_correct, ← graph]
  exact ⟨fun ⟨u,hu,hg⟩ => (uniq hu hw) ▸ hg,fun hg => ⟨w,hw,hg⟩⟩

/-- Enumerate graph formats with auxiliary coefficient slots and eliminate
    the slots at compilation. Input and output keep their original dimensions. -/
def SearchLimits.templateCatalog (limits : SearchLimits) (k : ℕ) (target : Prenex ℚ (p+t)) :=
  let extended := withAux k target
  let leaves := (limits.constructions extended).map (Construction.bindCoefficients target)
  derivedCatalog target leaves signCost emitWords

def SearchLimits.compileTemplates (limits : SearchLimits) (k : ℕ) (target : Prenex ℚ (p+t)) :=
  let D := limits.templateCatalog k target
  D.compile RealModel.rational target (limits.depth D)

/-- Pointwise bounded graph formats suffice, even when the coefficients of a
    realizing graph vary arbitrarily between fibers. -/
theorem SearchLimits.compileTemplates_of_cover (limits : SearchLimits) (automatic : limits.observations = none)
    (k : ℕ) (target : Prenex ℚ (p+t))
    (cover : ∀ a : RealizationRegion.Point p, ∃ C ∈ limits.constructions (withAux k target),
      ∃ b : RealizationRegion.Point k, ∃ h : C.pair.realization ≃ₜ fiber RealModel.rational target a,
        IsGraph h (relation RealModel.rational C.graph (Fin.append a b))) :
    (limits.compileTemplates k target).result.isSome = true := by
  let D := limits.templateCatalog k target
  have horizon : limits.depth D = D.tests.eraseDups.length := by simp [depth, automatic]
  change (D.compile RealModel.rational target (limits.depth D)).result.isSome = true
  rw [horizon]
  apply (derivedCatalog_complete ..).mpr
  intro a
  obtain ⟨C,mem,b,ok⟩ := cover a
  exact ⟨C.bindCoefficients target,List.mem_map_of_mem mem,C.bindCoefficients_correct target a b ok⟩

end CertifiedTopology.SimplicialConstruction
