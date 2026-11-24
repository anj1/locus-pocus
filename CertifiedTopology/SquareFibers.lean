module

public import CertifiedTopology.PowerGraph

@[expose] public section

namespace CertifiedTopology.SquareFibers

open Set TopologyArtifact PowerGraph

/-- A simultaneous sign decomposition for two continuous squared coordinates. -/
structure Base (n : ℕ) where
  region : Fin n → Set ℝ
  incident : Fin n → Fin n → Bool
  rad : ℝ → ℝ × ℝ
  cont : Continuous rad
  signs : Fin n → Side × Side
  sign_correct : ∀ i x, x ∈ region i →
    (side (rad x).1 0, side (rad x).2 0) = signs i
  partition : ∀ x, ∃! i, x ∈ region i
  nonempty : ∀ i, (region i).Nonempty
  locallyClosed : ∀ i, IsLocallyClosed (region i)
  contractible : ∀ i, ContractibleSpace (region i)
  frontier : ∀ i j x, x ∈ region j → (incident i j = true ↔ x ∈ closure (region i))

abbrev Cell (n : ℕ) := Fin n × Bool × Bool

def allowed (s : Side) (u : Bool) : Bool :=
  match s with
  | .below => false
  | .on => !u
  | .above => true

def layout {n : ℕ} (signs : Fin n → Side × Side) (inc : Fin n → Fin n → Bool) :
    Layout (Cell n) :=
  Layout.ofCells (((List.finRange n).product ([false,true].product [false,true])).filter
    fun (i,u,v) => allowed (signs i).1 u && allowed (signs i).2 v)
    fun (i,u,v) (j,a,b) => inc i j && (u == a || (signs j).1 == .on) &&
      (v == b || (signs j).2 == .on)

noncomputable def root (u : Bool) (a : ℝ) := if u then √a else -√a

private theorem root_spec (a t : ℝ) :
    t^2 = a ↔ ∃ u, allowed (side a 0) u = true ∧ t = root u a := by
  rcases lt_trichotomy a 0 with h|rfl|h
  · simp [side, h, allowed, show t^2 ≠ a by nlinarith [sq_nonneg t]]
  · simp [side, allowed, root]
  · have e := Real.sq_sqrt h.le
    rw [← e, sq_eq_sq_iff_eq_or_eq_neg, e]
    simp [side, h.not_gt, h.ne', allowed, root, Bool.exists_bool, or_comm]

private theorem root_eq (a : ℝ) (u v : Bool) (hv : allowed (side a 0) v = true) :
    root u a = root v a ↔ u = v ∨ side a 0 = .on := by
  rcases lt_trichotomy a 0 with h|rfl|h
  · simp [side, h, allowed] at hv
  · simp [root, side]
  · have pos := Real.sqrt_pos.mpr h
    cases u <;> cases v <;> simp [root, side, h.not_gt, h.ne'] <;> linarith

variable {n : ℕ} (d : Base n)

abbrev Space := ℝ × (ℝ × ℝ)

noncomputable def path (s : Bool × Bool) (x : ℝ) : Space :=
  (x, root s.1 (d.rad x).1, root s.2 (d.rad x).2)

theorem path_isClosedEmbedding (s : Bool × Bool) : Topology.IsClosedEmbedding (path d s) := by
  have cont (u : Bool) : Continuous (root u) := by cases u <;> unfold root <;> dsimp <;> fun_prop
  let f := fun x => (root s.1 (d.rad x).1, root s.2 (d.rad x).2)
  have hf : Continuous f := ((cont _).comp d.cont.fst).prodMk ((cont _).comp d.cont.snd)
  refine ⟨isEmbedding_graph hf, ?_⟩
  convert hf.isClosed_graph using 1
  ext p
  exact ⟨fun ⟨x,e⟩ => e ▸ rfl, fun h => ⟨p.1, Prod.ext rfl (show f p.1 = p.2 from h)⟩⟩

noncomputable def carrier (c : Cell n) := path d c.2 '' d.region c.1

def locus := {p : Space | p.2.1^2 = (d.rad p.1).1 ∧ p.2.2^2 = (d.rad p.1).2}

private theorem mem_path (s : Bool × Bool) (S : Set ℝ) (p : Space) :
    p ∈ path d s '' S ↔ p.1 ∈ S ∧ p.2.1 = root s.1 (d.rad p.1).1 ∧
      p.2.2 = root s.2 (d.rad p.1).2 := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨h,rfl,rfl⟩
  · rintro ⟨h,hy,hz⟩
    exact ⟨p.1,h,Prod.ext rfl (Prod.ext hy.symm hz.symm)⟩

/-- Projection to the base coordinate identifies every signed graph with its base row. -/
noncomputable def cellModel (c : Cell n) : carrier d c ≃ₜ d.region c.1 :=
  ((path_isClosedEmbedding d c.2).isEmbedding.homeomorphImage (d.region c.1)).symm

abbrev Base.artifact := layout d.signs d.incident

private theorem Base.member (c : Cell n) : c ∈ d.artifact.cells ↔
    allowed (d.signs c.1).1 c.2.1 = true ∧ allowed (d.signs c.1).2 c.2.2 = true := by
  obtain ⟨i,u,v⟩ := c
  cases u <;> cases v <;> simp [Base.artifact, layout, Layout.ofCells]

theorem certified : Valid d.artifact (carrier d) (locus d) := by
  have nodup : d.artifact.cells.Nodup := by
    apply List.Nodup.filter
    apply List.Nodup.product (List.nodup_finRange n)
    decide
  refine ⟨(isClosed_eq (by fun_prop) (d.cont.fst.comp continuous_fst)).inter
    (isClosed_eq (by fun_prop) (d.cont.snd.comp continuous_fst)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [← List.exists_mem_iff_get (l := d.artifact.cells) (p := fun c => p ∈ carrier d c)]
    constructor
    · intro hp
      obtain ⟨i,hi,_⟩ := d.partition p.1
      obtain ⟨u,hu,hy⟩ := (root_spec _ _).mp hp.1
      obtain ⟨v,hv,hz⟩ := (root_spec _ _).mp hp.2
      exact ⟨(i,u,v), (Base.member d _).mpr (by rw [← d.sign_correct i _ hi]; exact ⟨hu,hv⟩),
        (mem_path d _ _ _).mpr ⟨hi,hy,hz⟩⟩
    · rintro ⟨c,hc,hp⟩
      obtain ⟨hi,hy,hz⟩ := (mem_path d _ _ _).mp hp
      obtain ⟨hu,hv⟩ := (d.member c).mp hc
      rw [← d.sign_correct _ _ hi] at hu hv
      exact ⟨(root_spec _ _).mpr ⟨_,hu,hy⟩, (root_spec _ _).mpr ⟨_,hv,hz⟩⟩
  · intro p i j hi hj
    let c := d.artifact.cells.get i
    let e := d.artifact.cells.get j
    obtain ⟨hx,hy,hz⟩ := (mem_path d c.2 _ p).mp hi
    obtain ⟨hx',hy',hz'⟩ := (mem_path d e.2 _ p).mp hj
    have row := (d.partition p.1).unique hx hx'
    have hc := (Base.member d c).mp (List.get_mem _ i)
    have he := (Base.member d e).mp (List.get_mem _ j)
    rw [← d.sign_correct _ _ hx] at hc
    rw [← d.sign_correct _ _ hx'] at he
    have uniqueRoot (a : ℝ) (u v : Bool) (hu : allowed (side a 0) u = true)
        (hv : allowed (side a 0) v = true) (eq : root u a = root v a) : u = v := by
      rcases (root_eq _ _ _ hv).mp eq with h|h
      · exact h
      · cases u <;> cases v <;> simp_all [allowed]
    exact nodup.injective_get (Prod.ext row (Prod.ext
      (uniqueRoot _ _ _ hc.1 he.1 (hy.symm.trans hy'))
      (uniqueRoot _ _ _ hc.2 he.2 (hz.symm.trans hz'))))
  · intro i
    exact (d.nonempty _).image _
  · intro i
    exact (d.locallyClosed _).image (path_isClosedEmbedding d _).isInducing (path_isClosedEmbedding d _).isClosed_range.isLocallyClosed
  · intro i
    let c := d.artifact.cells.get i
    let := d.contractible c.1
    exact (cellModel d c).contractibleSpace
  · intro i j p hp
    let c := d.artifact.cells.get i
    let e := d.artifact.cells.get j
    obtain ⟨hx,hy,hz⟩ := (mem_path d e.2 _ p).mp hp
    have he := (Base.member d e).mp (List.get_mem _ j)
    rw [← d.sign_correct _ _ hx] at he
    change _ ↔ p ∈ closure (path d c.2 '' d.region c.1)
    rw [(path_isClosedEmbedding d c.2).isClosedMap.closure_image_eq_of_continuous
      (path_isClosedEmbedding d c.2).continuous, mem_path]
    change (layout d.signs d.incident).incident i j = true ↔ _
    have inc := Layout.incident_ofCells _ (fun (i,u,v) (j,a,b) => d.incident i j &&
      (u == a || (d.signs j).1 == .on) && (v == b || (d.signs j).2 == .on)) i j
    rw [show (layout d.signs d.incident).incident i j = _ from inc]
    change ((d.incident c.1 e.1 && (c.2.1 == e.2.1 || (d.signs e.1).1 == .on)) &&
      (c.2.2 == e.2.2 || (d.signs e.1).2 == .on)) = true ↔ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc]
    rw [d.frontier c.1 e.1 _ hx, ← d.sign_correct e.1 _ hx, hy, hz,
      eq_comm (a := root e.2.1 _) (b := root c.2.1 _),
      eq_comm (a := root e.2.2 _) (b := root c.2.2 _),
      root_eq _ _ _ he.1, root_eq _ _ _ he.2]

noncomputable def ofDiagram {P Q D : Polynomial ℝ} (pos : ∀ x, 0 < D.eval x)
    (t : Isolation.Diagram [P,Q]) {n : ℕ} (shape : Fin n → Slice ℝ)
    (signs : Fin n → Side × Side) (inc : Fin n → Fin n → Bool)
    (inj : Function.Injective shape)
    (rows : t.rows = (List.finRange n).map (fun i => (shape i, [(signs i).1,(signs i).2])))
    (ne : ∀ i, (Plane.strip (shape i)).Nonempty)
    (front : ∀ i j x, x ∈ Plane.strip (shape j) →
      (inc i j = true ↔ x ∈ closure (Plane.strip (shape i)))) : Base n where
  rad x := (P.eval x / D.eval x, Q.eval x / D.eval x)
  cont := (P.continuous.div D.continuous (fun x => (pos x).ne')).prodMk
    (Q.continuous.div D.continuous (fun x => (pos x).ne'))
  region i := Plane.strip (shape i)
  signs := signs
  incident := inc
  nonempty := ne
  locallyClosed i := strip_locallyClosed _
  contractible i := (Plane.convex_strip _).contractibleSpace (ne i)
  frontier := front
  sign_correct i x hx := by
    have h := t.valid (shape i, [(signs i).1,(signs i).2]) (by
      rw [rows]; exact List.mem_map_of_mem (List.mem_finRange i)) x hx
    have same (a : ℝ) : side (a / D.eval x) 0 = side a 0 := by
      simp [side, div_lt_iff₀ (pos x), div_eq_zero_iff, (pos x).ne']
    have hs : side (P.eval x) 0 = (signs i).1 ∧ side (Q.eval x) 0 = (signs i).2 := by
      simpa using h
    exact Prod.ext ((same _).trans hs.1) ((same _).trans hs.2)
  partition x := by
    obtain ⟨r,⟨hr,hx⟩,hu⟩ := t.partition x
    rw [rows] at hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨i,hx,fun j hj => inj (congrArg Prod.fst (hu (shape j,[(signs j).1,(signs j).2]) ⟨?_,hj⟩))⟩
    rw [rows]
    exact List.mem_map_of_mem (List.mem_finRange j)

end CertifiedTopology.SquareFibers
