module

public import CertifiedTopology.CADArcGeometry
public import CertifiedTopology.GermRootCount
public import CertifiedTopology.CADPrefix

@[expose] public section

namespace CertifiedTopology.CADArcCounts
open Set Filter ExecutableIsolation CylindricalData ComputableCAD CADDecision
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {model : RealModel K}

def rowNumber (c : Code K 2) : ℕ := match c with | .lift _ _ j => j

/-- A single counting pass for a whole stack above an algebraic CAD arc.
Only the fence tests and the original arc description are projected. The
source projection is retained from the existing lift as proof data. -/
def produce (onGerm : ComputableCAD.Cell model 1 → Prop) (splitAt : Multi K 1)
    (recognize : (d : ComputableCAD.Cell model 1) → Option (PLift (onGerm d)))
    (b : ComputableCAD.Cell model 2) (ps : List (Poly K 2))
    (invariant : b.Invariant (ComputableCAD.project ps)) {f : ℕ}
    (cuts : Vector (Multi K 2) f) :
    Option {values : Vector ℕ f // ∃ (d : ComputableCAD.Cell model 1)
      (c : ComputableCAD.Cell model 2) (q : Poly K 1) (j : ℕ),
      c.code = Code.lift d.code q j ∧ j % 2 = 1 ∧ c.carrier ⊆ b.carrier ∧ onGerm d ∧
      ∀ i x, x ∈ c.carrier → values.get i =
        countBelow (sortedRoots (specialized model (stackSource b ps) x))
          (Multi.evalHom model.hom x (cuts.get i))} := by
  let plan := (describeCell b).compile model
  let fences := cuts.toList.flatMap (fun cut => ps.map (fun p => evalAtCut p cut))
  let tests := plan.tests ++ fences
  let base := ComputableCAD.cad model 1 (splitAt :: ComputableCAD.project tests)
  let attemptBase (d : {d // d ∈ base.cells}) :=
    match recognize d.val with
    | none => none
    | some chart =>
      have baseInv : d.val.Invariant (ComputableCAD.project tests) :=
        fun x hx p hp => base.invariant d.val d.property x hx p (List.mem_cons_of_mem _ hp)
      let stack := ComputableCAD.lift d.val tests baseInv
      let attempt (c : {c // c ∈ stack.cells}) :=
        if odd : rowNumber c.val.code % 2 = 1 then
          have invPlan : c.val.Invariant plan.tests :=
            fun x hx p hp => stack.invariant c.val c.property x hx p (List.mem_append_left _ hp)
          if hit : plan.evaluate c.val invPlan = true then
            have contained : c.val.carrier ⊆ b.carrier := by
              intro x hx
              rw [← describeCell_correct b]
              exact (plan.correct c.val invPlan x hx).mp hit
            have inv : c.val.Invariant (ComputableCAD.project ps) := by
              intro x hx p hp
              rw [ComputableCAD.Cell.sign_correct]
              exact (invariant x (contained hx) p hp).trans
                (invariant c.val.sample.value (contained c.val.sample_mem) p hp).symm
            have fence (i : Fin f) (p : Poly K 2) (hp : p ∈ ps) :
                c.val.Invariant [evalAtCut p (cuts.get i)] := by
              intro x hx v hv
              obtain rfl := List.mem_singleton.mp hv
              apply stack.invariant c.val c.property x hx
              exact List.mem_append_right _ (List.mem_flatMap.mpr
                ⟨cuts.get i,by simp [Vector.get],List.mem_map.mpr ⟨p,hp,rfl⟩⟩)
            let values := unionCountsAt c.val.sample ps cuts
            some (⟨values,by
              obtain ⟨q,j,code⟩ := lift_code d.val tests baseInv c.property
              have parity : j % 2 = 1 := by simpa only [code,rowNumber] using odd
              refine ⟨d.val,c.val,q,j,code,parity,contained,chart.down,?_⟩
              intro i x hx
              rw [unionCountsAt_correct c.val ps cuts inv i,
                stackSource_roots_eq b c.val ps invariant inv x (contained hx) hx]
              exact union_rootCount_uniform c.val ps (cuts.get i) inv (fence i) x hx⟩ :
              {values : Vector ℕ f // ∃ (d : ComputableCAD.Cell model 1)
                (c : ComputableCAD.Cell model 2) (q : Poly K 1) (j : ℕ),
                c.code = Code.lift d.code q j ∧ j % 2 = 1 ∧ c.carrier ⊆ b.carrier ∧ onGerm d ∧
                ∀ i x, x ∈ c.carrier → values.get i =
                  countBelow (sortedRoots (specialized model (stackSource b ps) x))
                    (Multi.evalHom model.hom x (cuts.get i))})
          else none
        else none
      stack.cells.attach.findSome? attempt
  exact base.cells.attach.findSome? attemptBase

end CertifiedTopology.CADArcCounts
