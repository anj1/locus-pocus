module

public import CertifiedTopology.CADDecision

@[expose] public section

namespace CertifiedTopology.CADDecision

open ExecutableIsolation ComputableCAD

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

namespace SignFormula

variable {m : ℕ}

def renamePoly (p : Poly K n) (i : Fin n → Fin m) : Poly K m :=
  PolynomialData.mapData (Multi.evalHom (Multi.constantHom m) (Multi.coordinate ∘ i)) p

omit [IsStrictOrderedRing K] in
theorem specialized_renamePoly (model : RealModel K) (x : Fin m → ℝ)
    (p : Poly K n) (i : Fin n → Fin m) :
    specialized model (renamePoly p i) x = specialized model p (x ∘ i) := by
  unfold renamePoly specialized
  rw [PolynomialData.polynomial_mapData, Polynomial.map_map]
  congr 1
  ext q
  change Multi.evalHom model.hom x (Multi.substitute q _) = _
  simp [Multi.substitute_correct, Function.comp_def]

def rename (i : Fin n → Fin m) : SignFormula K n → SignFormula K m
  | .truth b => .truth b
  | .atom p s => .atom (Multi.substitute p (Multi.coordinate ∘ i)) s
  | .not f => .not (rename i f)
  | .and f g => .and (rename i f) (rename i g)
  | .or f g => .or (rename i f) (rename i g)
  | .rootCount p cut k => .rootCount (renamePoly p i) (Multi.substitute cut (Multi.coordinate ∘ i)) k

theorem rename_correct (model : RealModel K) (i : Fin n → Fin m) (x : Fin m → ℝ) (f : SignFormula K n) :
    (f.rename i).holds model x ↔ f.holds model (x ∘ i) := by
  induction f with
  | truth b => rfl
  | atom p s => simp [rename, holds, Multi.substitute_correct, Function.comp_def]
  | not f ih => exact not_congr ih
  | and f g ih jh => exact and_congr ih jh
  | or f g ih jh => exact or_congr ih jh
  | rootCount p cut k =>
    simp [rename, holds, specialized_renamePoly, Multi.substitute_correct, Function.comp_def]

end SignFormula

namespace Prenex

def extendIndex {n m : ℕ} (i : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.lastCases (Fin.last m) (Fin.castSucc ∘ i)

theorem snoc_extendIndex {n m : ℕ} (i : Fin n → Fin m) (x : Fin m → ℝ) (y : ℝ) :
    Fin.snoc x y ∘ extendIndex i = Fin.snoc (x ∘ i) y := by
  funext j
  cases j using Fin.lastCases <;> simp [extendIndex, Function.comp_def]

def rename : {n m : ℕ} → (Fin n → Fin m) → Prenex K n → Prenex K m
  | _, _, i, .matrix f => .matrix (f.rename i)
  | _, _, i, .exists_ f => .exists_ (rename (extendIndex i) f)
  | _, _, i, .forall_ f => .forall_ (rename (extendIndex i) f)
  | _, _, i, .and f g => .and (rename i f) (rename i g)
  | _, _, i, .or f g => .or (rename i f) (rename i g)

theorem rename_correct (model : RealModel K) :
    ∀ {n m : ℕ} (i : Fin n → Fin m) (x : Fin m → ℝ) (f : Prenex K n),
    (f.rename i).holds model x ↔ f.holds model (x ∘ i)
  | _, _, i, x, .matrix f => f.rename_correct model i x
  | _, _, i, x, .exists_ f => by
    apply exists_congr
    intro y
    exact (rename_correct model (extendIndex i) (Fin.snoc x y) f).trans (by rw [snoc_extendIndex])
  | _, _, i, x, .forall_ f => by
    apply forall_congr'
    intro y
    exact (rename_correct model (extendIndex i) (Fin.snoc x y) f).trans (by rw [snoc_extendIndex])
  | _, _, i, x, .and f g => and_congr (rename_correct model i x f) (rename_correct model i x g)
  | _, _, i, x, .or f g => or_congr (rename_correct model i x f) (rename_correct model i x g)

def weaken {n : ℕ} (f : Prenex K n) : Prenex K (n+1) := f.rename Fin.castSucc

theorem weaken_correct (model : RealModel K) {n : ℕ} (f : Prenex K n)
    (x : Fin n → ℝ) (y : ℝ) :
    f.weaken.holds model (Fin.snoc x y) ↔ f.holds model x := by
  have e : Fin.snoc x y ∘ Fin.castSucc = x := by
    funext i
    exact @Fin.snoc_castSucc n (fun _ => ℝ) y x i
  exact (rename_correct model Fin.castSucc _ f).trans (by rw [e])

def neg : {n : ℕ} → Prenex K n → Prenex K n
  | _, .matrix f => .matrix (.not f)
  | _, .exists_ f => .forall_ (neg f)
  | _, .forall_ f => .exists_ (neg f)
  | _, .and f g => .or (neg f) (neg g)
  | _, .or f g => .and (neg f) (neg g)

omit [IsStrictOrderedRing K] in
theorem neg_correct (model : RealModel K) :
    ∀ {n : ℕ} (f : Prenex K n) (x : Fin n → ℝ),
      f.neg.holds model x ↔ ¬f.holds model x
  | _, .matrix _, _ => Iff.rfl
  | _, .exists_ f, x => (forall_congr' fun y => neg_correct model f (Fin.snoc x y)).trans not_exists.symm
  | _, .forall_ f, x => (exists_congr fun y => neg_correct model f (Fin.snoc x y)).trans not_forall.symm
  | _, .and f g, x => by
    change ((f.neg.holds model x) ∨ g.neg.holds model x) ↔ _
    rw [neg_correct, neg_correct]
    exact not_and_or.symm
  | _, .or f g, x => by
    change ((f.neg.holds model x) ∧ g.neg.holds model x) ↔ _
    rw [neg_correct, neg_correct]
    exact not_or.symm

/-- Boolean branches keep their quantified variables local to each operand. -/
def both (a b : Prenex K n) : Prenex K n :=
  match a, b with
  | .matrix f, .matrix g => .matrix (.and f g)
  | f, g => .and f g

omit [IsStrictOrderedRing K] in
theorem both_correct (model : RealModel K) (a b : Prenex K n) (x : Fin n → ℝ) :
    (both a b).holds model x ↔ a.holds model x ∧ b.holds model x := by
  cases a <;> cases b <;> rfl

def matrixAnd (a : SignFormula K n) (b : Prenex K n) : Prenex K n :=
  both (.matrix a) b

omit [IsStrictOrderedRing K] in
theorem matrixAnd_correct (model : RealModel K) (a : SignFormula K n)
    (b : Prenex K n) (x : Fin n → ℝ) :
    (matrixAnd a b).holds model x ↔ a.holds model x ∧ b.holds model x :=
  both_correct model (.matrix a) b x

def either (a b : Prenex K n) : Prenex K n :=
  match a, b with
  | .matrix f, .matrix g => .matrix (.or f g)
  | f, g => .or f g

omit [IsStrictOrderedRing K] in
theorem either_correct (model : RealModel K) (a b : Prenex K n) (x : Fin n → ℝ) :
    (either a b).holds model x ↔ a.holds model x ∨ b.holds model x := by
  cases a <;> cases b <;> rfl

end Prenex
end CertifiedTopology.CADDecision
