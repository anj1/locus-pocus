module

public import CertifiedTopology.SimplicialConstruction

@[expose] public section

namespace CertifiedTopology.CompactRealization

open Set CADDecision ExecutableIsolation RealizationRegion SimplicialConstruction
abbrev Vec := RealizationRegion.Point

variable {n p v : ℕ}

noncomputable def denominator (x : Vec n) : ℝ := 1 + ∑ i, x i ^ 2

theorem denominator_pos (x : Vec n) : 0 < denominator x := by
  unfold denominator
  positivity

/-- The pole is zero; the last coordinate is positive everywhere on the affine chart. -/
noncomputable def encode (x : Vec n) : Vec (n+1) :=
  Fin.snoc (fun i => x i / denominator x) (1 / denominator x)

noncomputable def decode (z : Vec (n+1)) : Vec n := fun i => z i.castSucc / z (Fin.last n)

theorem continuous_encode : Continuous (encode (n := n)) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases <;> simp only [encode, Fin.snoc_last, Fin.snoc_castSucc]
  all_goals apply Continuous.div <;> first | exact fun x => (denominator_pos x).ne' | unfold denominator; fun_prop | fun_prop

@[simp] theorem decode_encode (x : Vec n) : decode (encode x) = x := by
  funext i
  simp [decode, encode, (denominator_pos x).ne']

theorem encode_last_pos (x : Vec n) : 0 < encode x (Fin.last n) := by
  simp [encode, denominator_pos]

theorem encode_ne_zero (x : Vec n) : encode x ≠ 0 := by
  intro h
  have e := congrFun h (Fin.last n)
  exact (encode_last_pos x).ne' e

def sphere (n : ℕ) : Set (Vec (n+1)) :=
  {z | (∑ i : Fin (n+1), z i ^ 2) = z (Fin.last n)}

theorem encode_mem_sphere (x : Vec n) : encode x ∈ sphere n := by
  change ∑ i, encode x i ^ 2 = _
  rw [Fin.sum_univ_castSucc]
  simp only [encode, Fin.snoc_castSucc, Fin.snoc_last, div_pow, one_pow, ← Finset.sum_div]
  field_simp [(denominator_pos x).ne']
  unfold denominator
  ring

theorem last_zero_iff {z : Vec (n+1)} (hz : z ∈ sphere n) : z (Fin.last n) = 0 ↔ z = 0 := by
  constructor
  · intro h
    have eq : ∑ i, z i ^ 2 = 0 := hz.trans h
    funext i
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j))).mp eq i (Finset.mem_univ i)
  · rintro rfl
    rfl

theorem encode_decode {z : Vec (n+1)} (hz : z ∈ sphere n) (hn : z ≠ 0) : encode (decode z) = z := by
  have u := mt (last_zero_iff hz).mp hn
  have sum : (∑ i : Fin n, z i.castSucc ^ 2) + z (Fin.last n) ^ 2 = z (Fin.last n) := by
    rw [← Fin.sum_univ_castSucc (fun j => z j ^ 2)]
    exact hz
  have den : denominator (decode z) = 1 / z (Fin.last n) := by
    simp only [denominator, decode, div_pow, ← Finset.sum_div]
    field_simp [u]
    nlinarith
  funext i
  cases i using Fin.lastCases <;> simp [encode, decode, den, u]

theorem sphere_compact (n : ℕ) : IsCompact (sphere n) := by
  have closed : IsClosed (sphere n) := isClosed_eq (by fun_prop) (continuous_apply _)
  apply (isCompact_Icc (α := Vec (n+1)) (a := fun _ => -1) (b := fun _ => 1)).of_isClosed_subset closed
  intro z hz
  have bound (i : Fin (n+1)) : z i ^ 2 ≤ z (Fin.last n) := by
    calc
      _ ≤ ∑ j, z j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      _ = _ := hz
  have last : z (Fin.last n) ≤ 1 := by nlinarith [bound (Fin.last n), sq_nonneg (z (Fin.last n) - 1)]
  constructor
  · intro i
    change -1 ≤ z i
    nlinarith [bound i, sq_nonneg (z i + 1)]
  · intro i
    change z i ≤ 1
    nlinarith [bound i, sq_nonneg (z i - 1)]

noncomputable def compactModel (S : Set (Vec n)) : Set (Vec (n+1)) := insert 0 (encode '' S)

theorem punctured_iff {S : Set (Vec n)} {z : Vec (n+1)} (nz : z ≠ 0) :
    z ∈ compactModel S ↔ z ∈ sphere n ∧ decode z ∈ S := by
  constructor
  · rintro (eq | ⟨x,hx,rfl⟩)
    · exact (nz eq).elim
    · exact ⟨encode_mem_sphere x, by simpa using hx⟩
  · rintro ⟨hz, hx⟩
    exact Or.inr ⟨decode z,hx,encode_decode hz nz⟩

noncomputable def punctured (S : Set (Vec n)) := compactModel S \ {0}

noncomputable def chart (S : Set (Vec n)) : S ≃ₜ punctured S where
  toFun x := ⟨encode x.val, Or.inr ⟨x.val,x.property,rfl⟩, encode_ne_zero _⟩
  invFun z := ⟨decode z.val, ((punctured_iff z.property.2).mp z.property.1).2⟩
  left_inv x := Subtype.ext (decode_encode _)
  right_inv z := Subtype.ext (encode_decode ((punctured_iff z.property.2).mp z.property.1).1 z.property.2)
  continuous_toFun := (continuous_encode.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun a : punctured S => a.val i.castSucc / a.val (Fin.last n))
    apply Continuous.div ((continuous_apply i.castSucc).comp continuous_subtype_val)
      ((continuous_apply (Fin.last n)).comp continuous_subtype_val)
    intro z
    exact mt (last_zero_iff ((punctured_iff z.property.2).mp z.property.1).1).mp z.property.2


theorem compactModel_compact {S : Set (Vec n)} (closed : IsClosed S) : IsCompact (compactModel S) := by
  let U := {z : Vec (n+1) | z (Fin.last n) ≠ 0 ∧ decode z ∉ S}
  have isOpenU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z ⟨hu, hs⟩
    have cont : ContinuousAt decode z := by
      apply continuousAt_pi.mpr
      intro i
      exact (continuous_apply i.castSucc).continuousAt.div (continuous_apply _).continuousAt hu
    exact Filter.inter_mem ((isOpen_ne_fun (continuous_apply _) continuous_const).mem_nhds hu)
      (cont.preimage_mem_nhds (closed.isOpen_compl.mem_nhds hs))
  have eq : compactModel S = sphere n ∩ Uᶜ := by
    ext z
    by_cases hz : z = 0
    · subst z
      simp [sphere, compactModel, U]
    · rw [punctured_iff hz]
      change _ ↔ z ∈ sphere n ∧ ¬(z (Fin.last n) ≠ 0 ∧ decode z ∉ S)
      apply and_congr_right
      intro h
      simp [mt (last_zero_iff h).mp hz]
  rw [eq]
  exact (sphere_compact n).inter_right isOpenU.isClosed_compl

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def spherePolynomial (n : ℕ) : Multi K (n+1) :=
  (∑ i, Multi.coordinate i ^ 2) - Multi.coordinate (Fin.last n)

omit [IsStrictOrderedRing K] in
theorem spherePolynomial_correct (model : RealModel K) (z : Vec (n+1)) :
    Multi.evalHom model.hom z (spherePolynomial n) = 0 ↔ z ∈ sphere n := by
  simp [spherePolynomial, sphere, map_sum, Multi.eval_coordinate, sub_eq_zero]

def encodeFormula (n : ℕ) : SignFormula K (n+(n+1)) :=
  let y (j : Fin (n+1)) : Multi K (n+(n+1)) := Multi.coordinate (Fin.natAdd n j)
  let u := y (Fin.last n)
  .and ((SignFormula.atom (spherePolynomial n) .on).rename (Fin.natAdd n))
    (.and (.not (.atom u .on)) (.all ((List.finRange n).map fun i =>
      .atom (y i.castSucc - u * Multi.coordinate (Fin.castAdd (n+1) i)) .on)))

theorem encodeFormula_correct (model : RealModel K) (x : Vec n) (z : Vec (n+1)) :
    (encodeFormula n).holds model (Fin.append x z) ↔ z = encode x := by
  have right : Fin.append x z ∘ Fin.natAdd n = z := by funext i; simp
  simp only [encodeFormula, SignFormula.holds, SignFormula.rename_correct, right, side_on,
    spherePolynomial_correct, SignFormula.all_correct, List.forall_mem_map, List.mem_finRange,
    true_implies, Multi.eval_coordinate, map_sub, map_mul, Fin.append_right, Fin.append_left, sub_eq_zero]
  constructor
  · rintro ⟨hs, hu, coords⟩
    have dec : decode z = x := by
      funext i
      exact (div_eq_iff hu).mpr ((coords i).trans (mul_comm _ _))
    rw [← dec, encode_decode hs (mt (last_zero_iff hs).mpr hu)]
  · rintro rfl
    refine ⟨encode_mem_sphere x, (encode_last_pos x).ne', fun i => ?_⟩
    simp [encode, div_eq_mul_inv, mul_comm]

private theorem comp_blocks {A B : Type} {i j : ℕ} (f : A → B) (a : Fin i → A) (b : Fin j → A) :
    f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b) := by
  funext k
  cases k using Fin.addCases <;> simp

/-- Substitute the rational affine chart in a compact triangulation graph. -/
def affineGraph (g : Prenex K (p+(v+(n+1)))) : Prenex K (p+(v+n)) :=
  let a := Fin.castAdd (n+1) ∘ Fin.castAdd (v+n)
  let b := Fin.castAdd (n+1) ∘ Fin.natAdd p ∘ Fin.castAdd n
  let x := Fin.castAdd (n+1) ∘ Fin.natAdd p ∘ Fin.natAdd v
  let z := Fin.natAdd (p+(v+n))
  existsVector (p+(v+n)) (n+1) ((g.rename (Fin.append a (Fin.append b z))).both
    (.matrix ((encodeFormula n).rename (Fin.append x z))))

theorem affineGraph_correct (model : RealModel K) (g : Prenex K (p+(v+(n+1))))
    (a : Vec p) (b : Vec v) (x : Vec n) :
    relation model (affineGraph g) a b x ↔ relation model g a b (encode x) := by
  unfold affineGraph relation
  simp only [existsVector_correct, Prenex.both_correct, Prenex.rename_correct, Prenex.holds,
    SignFormula.rename_correct, comp_blocks]
  simp [Function.comp_def, encodeFormula_correct]


/-- Restrict a compact triangulation compatible with the pole to its unmarked faces. -/
noncomputable def restrictPole {S : Set (Vec n)} (P : Pair v)
    (h : space P.faces ≃ₜ compactModel S)
    (mark : ∀ u : space P.faces, u.val ∈ space P.marked ↔ (h u).val = 0) :
    P.realization ≃ₜ punctured S where
  toFun u :=
    let src : space P.faces := ⟨u.val, u.property.1⟩
    ⟨(h src).val, (h src).property, mt (mark src).mpr u.property.2⟩
  invFun z :=
    let dst : compactModel S := ⟨z.val, z.property.1⟩
    let u := h.symm dst
    ⟨u.val, u.property, fun hm => z.property.2 (by simpa [u, dst] using (mark u).mp hm)⟩
  left_inv u := Subtype.ext (congrArg (fun b : space P.faces => b.val) (h.symm_apply_apply ⟨u.val, u.property.1⟩))
  right_inv z := Subtype.ext (congrArg (fun d : compactModel S => d.val)
    (h.apply_symm_apply ⟨z.val, z.property.1⟩))
  continuous_toFun := (continuous_subtype_val.comp (h.continuous.comp
    (continuous_subtype_val.subtype_mk fun u : P.realization => u.property.1))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (h.symm.continuous.comp
    (continuous_subtype_val.subtype_mk fun z : punctured S => z.property.1))).subtype_mk _

def affineConstruction (P : Pair v) (g : Prenex K (p+(v+(n+1)))) : Construction K p n where
  vertices := v
  pair := P
  graph := affineGraph g

/-- One graph transformation recovers the original affine fiber, with exactly
    the faces and vertices supplied by the marked compact triangulation. -/
theorem affineConstruction_correct (model : RealModel K) (P : Pair v) (g : Prenex K (p+(v+(n+1))))
    (a : Vec p) (S : Set (Vec n)) (h : space P.faces ≃ₜ compactModel S)
    (mark : ∀ u : space P.faces, u.val ∈ space P.marked ↔ (h u).val = 0)
    (graph : IsGraph h (relation model g a)) :
    ∃ H : P.realization ≃ₜ S, IsGraph H (relation model (affineConstruction P g).graph a) := by
  let H := (restrictPole P h mark).trans (chart S).symm
  refine ⟨H, fun b x => ?_⟩
  change relation model (affineGraph g) a b x ↔ _
  rw [affineGraph_correct, graph]
  constructor
  · rintro ⟨u, rfl, hu⟩
    have unmarked : u.val ∉ space P.marked := fun hm => encode_ne_zero x (hu.symm.trans ((mark u).mp hm))
    refine ⟨⟨u.val, u.property, unmarked⟩, rfl, ?_⟩
    change decode (h u).val = x
    rw [hu, decode_encode]
  · rintro ⟨u, rfl, rfl⟩
    let b : space P.faces := ⟨u.val, u.property.1⟩
    have nz : (h b).val ≠ 0 := mt (mark b).mpr u.property.2
    exact ⟨b, rfl, (encode_decode ((punctured_iff nz).mp (h b).property).1 nz).symm⟩

end CertifiedTopology.CompactRealization
