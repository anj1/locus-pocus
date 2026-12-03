module

public import CertifiedTopology.RealizationRegion

@[expose] public section

namespace CertifiedTopology.DefinableChoice

open CADDecision ExecutableIsolation CylindricalData ComputableCAD RealizationRegion Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p : ℕ}

def row (model : RealModel K) (f : Prenex K (p+1)) (a : RealizationRegion.Point p) : Set ℝ :=
  {z | f.holds model (Fin.snoc a z)}

def leForm {V : Type} (x y : V) : RealizationRegion.Formula K V :=
  .atom (.matrix (.not (.atom (Multi.coordinate (0 : Fin 2) - Multi.coordinate 1) .above))) ![x,y]

omit [IsStrictOrderedRing K] in
theorem leForm_correct {V : Type} (model : RealModel K) (v : V → ℝ) (x y : V) :
    (leForm x y).holds model v ↔ v x ≤ v y := by
  simp [leForm, Formula.holds, Prenex.holds, SignFormula.holds, side_above]

def cmpForm {V : Type} (lower : Bool) (x y : V) : RealizationRegion.Formula K V :=
  if lower then leForm x y else leForm y x

def boundForm {V : Type} (lower : Bool) (f : Prenex K (p+1)) (a : Fin p → V) (z : V) :
    RealizationRegion.Formula K V :=
  Formula.all 1 <| (RealizationRegion.Formula.atom f (Fin.snoc (old a) (newVars 0))).imp
    (cmpForm lower (.inl z) (newVars 0))

def endpointForm {V : Type} (lower : Bool) (f : Prenex K (p+1)) (a : Fin p → V) (z : V) :
    RealizationRegion.Formula K V :=
  (boundForm lower f a z).conj <| Formula.all 1 <|
    (boundForm lower f (old a) (newVars 0)).imp (cmpForm lower (newVars 0) (.inl z))

private theorem comp_snoc {A B : Type} {n : ℕ} (v : A → B) (x : Fin n → A) (z : A) :
    v ∘ Fin.snoc x z = Fin.snoc (v ∘ x) (v z) := by
  funext i
  cases i using Fin.lastCases <;> simp

omit [IsStrictOrderedRing K] in
private theorem boundForm_correct {V : Type} (model : RealModel K) (v : V → ℝ) (lo : Bool)
    (f : Prenex K (p+1)) (a : Fin p → V) (z : V) :
    (boundForm lo f a z).holds model v ↔
      v z ∈ (if lo then lowerBounds else upperBounds) (row model f (v ∘ a)) := by
  cases lo <;> simp only [boundForm, Formula.all_holds, Formula.imp_holds, cmpForm, Bool.false_eq_true,
    ↓reduceIte, leForm_correct, Formula.holds, comp_snoc, old, newVars]
  all_goals
    constructor
    · intro h w hw
      exact h (fun _ => w) hw
    · intro h y hy
      exact h hy

theorem endpointForm_correct {V : Type} (model : RealModel K) (v : V → ℝ) (lo : Bool)
    (f : Prenex K (p+1)) (a : Fin p → V) (z : V) :
    (endpointForm lo f a z).holds model v ↔
      (if lo then IsGLB else IsLUB) (row model f (v ∘ a)) (v z) := by
  cases lo <;> simp only [endpointForm, Formula.holds, Formula.all_holds, Formula.imp_holds,
    boundForm_correct, cmpForm, leForm_correct, Bool.false_eq_true, ↓reduceIte]
  all_goals
    apply and_congr_right
    intro _
    constructor
    · intro h w hw
      exact h (fun _ => w) hw
    · intro h y hy
      exact h hy

/-- Four scalar candidates suffice on each CAD row. Every candidate is
    restricted to the row, so empty rows contribute no witness. -/
inductive Position | zero | lower | upper | middle deriving DecidableEq

def Position.accepts (s : Set ℝ) (z : ℝ) : Position → Prop
  | .zero => z = 0
  | .lower => ∃ b, IsGLB s b ∧ z = b+1
  | .upper => ∃ b, IsLUB s b ∧ z = b-1
  | .middle => ∃ b c, IsGLB s b ∧ IsLUB s c ∧ z+z=b+c

theorem Position.unique (pos : Position) (s : Set ℝ) {x y : ℝ}
    (hx : pos.accepts s x) (hy : pos.accepts s y) : x = y := by
  cases pos with
  | zero => exact hx.trans hy.symm
  | lower | upper =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    rw [ha.unique hb]
  | middle =>
    obtain ⟨a,b,ha,hb,hx⟩ := hx
    obtain ⟨c,d,hc,hd,hy⟩ := hy
    rw [ha.unique hc, hb.unique hd] at hx
    linarith

def zeroAt {V : Type} (z : V) : RealizationRegion.Formula K V :=
  .atom (.matrix (.atom (Multi.coordinate (0 : Fin 1)) .on)) (fun _ => z)

def offsetAt {V : Type} (lo : Bool) (z b : V) : RealizationRegion.Formula K V :=
  let d : Multi K 2 := Multi.coordinate 0 - Multi.coordinate 1
  .atom (.matrix (.atom (if lo then d-1 else d+1) .on)) ![z,b]

def middleAt {V : Type} (z b c : V) : RealizationRegion.Formula K V :=
  let x (i : Fin 3) : Multi K 3 := Multi.coordinate i
  .atom (.matrix (.atom (x 0+x 0-x 1-x 2) .on)) ![z,b,c]

def positionFormula (pos : Position) (f : Prenex K (p+1)) : Prenex K (p+1) :=
  let a := Fin.castSucc (n := p)
  let z := Fin.last p
  let form : RealizationRegion.Formula K (Fin (p+1)) := match pos with
    | .zero => zeroAt z
    | .lower => .ex 1 ((endpointForm true f (old a) (newVars 0)).conj (offsetAt true (.inl z) (newVars 0)))
    | .upper => .ex 1 ((endpointForm false f (old a) (newVars 0)).conj (offsetAt false (.inl z) (newVars 0)))
    | .middle => .ex 2 ((endpointForm true f (old a) (newVars 0)).conj
        ((endpointForm false f (old a) (newVars 1)).conj (middleAt (.inl z) (newVars 0) (newVars 1))))
  f.both (form.compile id)

theorem positionFormula_correct (model : RealModel K) (pos : Position) (f : Prenex K (p+1))
    (a : RealizationRegion.Point p) (z : ℝ) :
    z ∈ row model (positionFormula pos f) a ↔ z ∈ row model f a ∧ pos.accepts (row model f a) z := by
  change (positionFormula pos f).holds model (Fin.snoc a z) ↔ _
  rw [positionFormula.eq_def, Prenex.both_correct, Formula.compile_correct]
  apply and_congr_right
  intro _
  cases pos <;> simp only [Bool.false_eq_true, Position.accepts, Formula.holds, endpointForm_correct, ↓reduceIte, zeroAt,
    offsetAt, middleAt, Prenex.holds, SignFormula.holds, side_on, map_sub, map_add, map_one,
    Multi.eval_coordinate, Function.comp_def, id_eq, old, newVars, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_castSucc, Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  case lower =>
    constructor
    · rintro ⟨y,h,e⟩; exact ⟨y 0,h,by linarith⟩
    · rintro ⟨b,h,e⟩; exact ⟨fun _ => b,h,by linarith⟩
  case upper =>
    constructor
    · rintro ⟨y,h,e⟩; exact ⟨y 0,h,by linarith⟩
    · rintro ⟨b,h,e⟩; exact ⟨fun _ => b,h,by linarith⟩
  case middle =>
    constructor
    · rintro ⟨y,h,k,e⟩; refine ⟨y 0,y 1,h,k,?_⟩; change z+z-y 0-y 1=0 at e; linarith
    · rintro ⟨b,c,h,k,e⟩; refine ⟨![b,c],h,k,?_⟩; simp; linarith


def positions := [Position.zero,.lower,.upper,.middle]

theorem slice_candidate (s : Slice ℝ) (A : Set ℝ) {w : ℝ} (hw : w ∈ A)
    (shape : A = {z | Univariate.contains s z}) :
    ∃ pos ∈ positions, ∃ z ∈ A, pos.accepts A z := by
  subst A
  cases s with
  | sectionAt r =>
    exact ⟨.middle,by decide,r,rfl,r,r,isGLB_singleton,isLUB_singleton,rfl⟩
  | sector lo hi =>
    cases lo with
    | none =>
      cases hi with
      | none => exact ⟨.zero, by decide, 0, by simp [Univariate.contains,Slice.Contains], rfl⟩
      | some u =>
        have E : {z | Univariate.contains (.sector none (some u)) z} = Iio u := by
          ext; simp [Univariate.contains,Slice.Contains,Aff.eval]
        rw [E]
        exact ⟨.upper,by decide,u-1,by change u-1<u; linarith,u,isLUB_Iio,rfl⟩
    | some l =>
      cases hi with
      | none =>
        have E : {z | Univariate.contains (.sector (some l) none) z} = Ioi l := by
          ext; simp [Univariate.contains,Slice.Contains,Aff.eval]
        rw [E]
        exact ⟨.lower,by decide,l+1,by change l<l+1; linarith,l,isGLB_Ioi,rfl⟩
      | some u =>
        have E : {z | Univariate.contains (.sector (some l) (some u)) z} = Ioo l u := by
          ext; simp [Univariate.contains,Slice.Contains,Aff.eval]
        rw [E] at hw ⊢
        have h := hw.1.trans hw.2
        exact ⟨.middle,by decide,(l+u)/2,⟨by linarith,by linarith⟩,l,u,isGLB_Ioo h,isLUB_Ioo h,by ring⟩

theorem cell_row_shape (model : RealModel K) (c : ComputableCAD.Cell model (p+1)) (a : RealizationRegion.Point p)
    {z : ℝ} (hz : Fin.snoc a z ∈ c.carrier) :
    ∃ s : Slice ℝ, row model (cellFormula model c.code) a = {w | Univariate.contains s w} := by
  cases he : c.code with
  | lift b q i =>
    change Fin.snoc a z ∈ c.code.carrier model at hz
    rw [he,Code.carrier_lift_snoc] at hz
    refine ⟨(realStack (q.polynomial.map (Multi.evalHom model.hom a))).getD i (.sector none none), Set.ext fun w => ?_⟩
    change (cellFormula model (.lift b q i)).holds model (Fin.snoc a w) ↔ _
    rw [cellFormula_correct model _ (he ▸ c.regular), Code.carrier_lift_snoc]
    exact and_iff_right hz.1

/-- Choose from the first nonempty scalar row; the list order is fixed at compilation. -/
def firstRow : List (Prenex K (p+1)) → Prenex K (p+1)
  | [] => .matrix (.truth false)
  | f :: fs => f.either (((Prenex.exists_ f).neg.weaken).both (firstRow fs))

theorem firstRow_correct (model : RealModel K) (fs : List (Prenex K (p+1))) (a : RealizationRegion.Point p) :
    row model (firstRow fs) a = (fs.find? (fun f => by classical exact decide (row model f a).Nonempty)).elim
      ∅ (fun f => row model f a) := by
  classical
  induction fs with
  | nil => ext; simp [row,firstRow,Prenex.holds,SignFormula.holds]
  | cons f fs ih =>
    ext z
    change (firstRow (f::fs)).holds model (Fin.snoc a z) ↔ _
    simp only [firstRow, Prenex.either_correct, Prenex.both_correct, Prenex.weaken_correct,
      Prenex.neg_correct, Prenex.holds, List.find?_cons]
    by_cases h : (row model f a).Nonempty
    · simp [h, show ∃ w, f.holds model (Fin.snoc a w) from h]
      rfl
    · have hn : ¬∃ w, f.holds model (Fin.snoc a w) := h
      simp [h, hn, show ¬f.holds model (Fin.snoc a z) from fun hz => hn ⟨z,hz⟩]
      exact Set.ext_iff.mp ih z

def candidates (model : RealModel K) (f : Prenex K (p+1)) :=
  (Prenex.regions model f).flatMap fun c =>
    positions.map fun pos => positionFormula pos (cellFormula model c.code)

def selectLast (model : RealModel K) (f : Prenex K (p+1)) := firstRow (candidates model f)

theorem selectLast_correct (model : RealModel K) (f : Prenex K (p+1)) (a : RealizationRegion.Point p) :
    let D := row model (selectLast model f) a
    D ⊆ row model f a ∧ D.Subsingleton ∧ (D.Nonempty ↔ (row model f a).Nonempty) := by
  classical
  let fs := candidates model f
  have safe (g) (hg : g ∈ fs) : row model g a ⊆ row model f a ∧ (row model g a).Subsingleton := by
    obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp hg
    obtain ⟨pos,hp,rfl⟩ := List.mem_map.mp mem
    constructor
    · intro z hz
      apply (Prenex.regions_correct model f _).mpr
      exact ⟨c,hc,(cellFormula_correct model _ c.regular _).mp ((positionFormula_correct ..).mp hz).1⟩
    · intro z hz w hw
      exact pos.unique _ ((positionFormula_correct ..).mp hz).2 ((positionFormula_correct ..).mp hw).2
  have cover (h : (row model f a).Nonempty) : ∃ g ∈ fs, (row model g a).Nonempty := by
    obtain ⟨w,hw⟩ := h
    obtain ⟨c,hc,hit⟩ := (Prenex.regions_correct model f _).mp hw
    obtain ⟨s,shape⟩ := cell_row_shape model c a hit
    obtain ⟨pos,hp,z,hz,ok⟩ := slice_candidate s _ ((cellFormula_correct model _ c.regular _).mpr hit) shape
    exact ⟨_,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨pos,hp,rfl⟩⟩,
      z,(positionFormula_correct ..).mpr ⟨hz,ok⟩⟩
  dsimp only [selectLast]
  rw [firstRow_correct]
  generalize e : fs.find? (fun g => decide (row model g a).Nonempty) = item
  cases item with
  | none =>
    have empty : ¬(row model f a).Nonempty := by
      rintro h
      obtain ⟨g,hg,hn⟩ := cover h
      simpa [hn] using (List.find?_eq_none.mp e g hg)
    exact ⟨empty_subset _,subsingleton_empty,by simp [empty]⟩
  | some g =>
    have hg := List.mem_of_find?_eq_some e
    have hn : (row model g a).Nonempty := by simpa using List.find?_some e
    exact ⟨(safe g hg).1,(safe g hg).2,⟨fun _ => hn.mono (safe g hg).1, fun _ => hn⟩⟩

/-- Choose auxiliary coordinates successively, testing existence of an extension
    before fixing each coordinate. All choices are first-order graph formulas. -/
def select (model : RealModel K) (p : ℕ) : (k : ℕ) → Prenex K (p+k) → Prenex K (p+k)
  | 0, f => f
  | k+1, f => (select model p k (.exists_ f)).weaken.both (selectLast model f)


/-- The selected fiber is contained in the requested fiber, contains at most
    one tuple, and is inhabited exactly when there exists a witness. -/
theorem select_correct (model : RealModel K) (a : RealizationRegion.Point p) :
    ∀ (k : ℕ) (f : Prenex K (p+k)),
    let D := fiber model (select model p k f) a
    let F := fiber model f a
    D ⊆ F ∧ D.Subsingleton ∧ (D.Nonempty ↔ F.Nonempty)
  | 0, f => ⟨Subset.rfl,fun _ _ _ _ => Subsingleton.elim _ _,Iff.rfl⟩
  | k+1, f => by
    let baseFiber := fiber model (select model p k (.exists_ f)) a
    obtain ⟨sub,unique,exists_prefix⟩ := select_correct model a k (.exists_ f)
    let D := fiber model (select model p (k+1) f) a
    have step (x : RealizationRegion.Point k) (z : ℝ) :
        Fin.snoc x z ∈ D ↔ x ∈ baseFiber ∧ z ∈ row model (selectLast model f) (Fin.append a x) := by
      change ((select model p k (.exists_ f)).weaken.both _).holds model (Fin.append a (Fin.snoc x z)) ↔ _
      rw [Fin.append_snoc, Prenex.both_correct, Prenex.weaken_correct]
      rfl
    have orig (x : RealizationRegion.Point k) (z : ℝ) :
        Fin.snoc x z ∈ fiber model f a ↔ z ∈ row model f (Fin.append a x) := by
      simp only [fiber,row,Set.mem_ofPred_eq]
      rw [Fin.append_snoc]
    have subD : D ⊆ fiber model f a := by
      intro y hy
      rw [← CADStacks.snoc_dropLast y] at hy ⊢
      exact (orig ..).mpr ((selectLast_correct model f _).1 ((step ..).mp hy).2)
    refine ⟨subD, ?_, ⟨fun h => h.mono subD, ?_⟩⟩
    · intro u hu v hv
      rw [← CADStacks.snoc_dropLast u] at hu ⊢
      rw [← CADStacks.snoc_dropLast v] at hv ⊢
      obtain ⟨pu,zu⟩ := (step ..).mp hu
      obtain ⟨pv,zv⟩ := (step ..).mp hv
      have e := unique pu pv
      rw [e] at zu ⊢
      rw [(selectLast_correct model f _).2.1 zu zv]
    · rintro ⟨w,hw⟩
      rw [← CADStacks.snoc_dropLast w] at hw
      obtain ⟨x,hx⟩ := exists_prefix.mpr ⟨_,CADStacks.last w,(orig ..).mp hw⟩
      obtain ⟨z,hz⟩ := (selectLast_correct model f _).2.2.mpr (sub hx)
      exact ⟨Fin.snoc x z,(step ..).mpr ⟨hx,hz⟩⟩

end CertifiedTopology.DefinableChoice
