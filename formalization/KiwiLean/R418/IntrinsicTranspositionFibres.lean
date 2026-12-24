import KiwiLean.R418.OmegaPartitionCongruences
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! A canonical symmetry shell obtained from the action alone. Two points are in the
same block exactly if their literal transposition belongs to the group. In the closed
action every simultaneous permutation preserving all these blocks belongs to the group:
only a finite list needs to be matched, using single transpositions. This gives
genuine independent block symmetry without assuming a partition theorem. -/
namespace KiwiLean.R418
open Finset
universe u
namespace IntrinsicTranspositions
variable {α:Type u} [DecidableEq α]

def relation (G:Subgroup (Equiv.Perm α)) : Setoid α where
  r x y := Equiv.swap x y∈G
  iseqv := ⟨fun x=>by rw [Equiv.swap_self]; exact G.one_mem,
    fun {x y} h=>(Equiv.swap_comm x y) ▸ h,fun xy yz=>SubmonoidClass.swap_mem_trans G xy yz⟩

theorem swap_image_iff (G:Subgroup (Equiv.Perm α)) (g:G) (x y:α) :
    Equiv.swap (g.val x) (g.val y)∈G ↔ Equiv.swap x y∈G := by
  have move (h:G) (a b:α) (hs:Equiv.swap a b∈G) : Equiv.swap (h.val a) (h.val b)∈G := by
    rw [Equiv.swap_apply_apply]; exact G.mul_mem (G.mul_mem h.property hs) (G.inv_mem h.property)
  refine ⟨fun k=>?_,move g x y⟩
  have e:=move g⁻¹ (g.val x) (g.val y) k
  change Equiv.swap (g.val.symm (g.val x)) (g.val.symm (g.val y))∈G at e
  simpa only [Equiv.symm_apply_apply] using e

def blocks (G:Subgroup (Equiv.Perm α)) : InvariantBlockSystem G :=
  ⟨relation G,swap_image_iff G⟩

private theorem swap_preserves (D:Setoid α) {a b:α} (same:D.r a b) (x:α) :
    D.r (Equiv.swap a b x) x := by
  by_cases left:x=a
  · subst x; rw [Equiv.swap_apply_left]; exact D.symm same
  by_cases right:x=b
  · subst x; rw [Equiv.swap_apply_right]; exact same
  rw [Equiv.swap_apply_of_ne_of_ne left right]

/-- Finite interpolation uses no closure/saturation assumption on the initial group and
works for arbitrary-cardinality block families. The interpolating word never crosses a block. -/
theorem interpolate (G:Subgroup (Equiv.Perm α)) (D:Setoid α)
    (swaps:∀ ⦃x y:α⦄,D.r x y→Equiv.swap x y∈G)
    (p:Equiv.Perm α) (inside:∀x,D.r (p x) x) (S:Finset α) :
    ∃h:G,(∀x,D.r (h.val x) x) ∧ ∀x∈S,h.val x=p x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,fun x=>D.refl x,by simp⟩
  | @insert a S fresh ih =>
    obtain ⟨h,hh,matchP⟩ := ih
    have same := D.trans (hh a) (D.symm (inside a))
    let swap := Equiv.swap (h.val a) (p a)
    let k:G := ⟨swap,swaps same⟩
    refine ⟨k*h,fun x=>D.trans (swap_preserves D same (h.val x)) (hh x),?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|prior
    · exact Equiv.swap_apply_left _ _
    · have ne:x≠a := ne_of_mem_of_not_mem prior fresh
      change Equiv.swap (h.val a) (p a) (h.val x)=p x
      rw [Equiv.swap_apply_of_ne_of_ne (fun eq=>ne (h.val.injective eq)) (fun eq=>ne (p.injective ((matchP x prior).symm.trans eq)))]
      exact matchP x prior

/-- All independent in-class motions lie in the actual finite-agreement closure,
even simultaneously on arbitrarily many infinite blocks. -/
theorem contains_all_block_permutations (G:Subgroup (Equiv.Perm α)) (p:Equiv.Perm α)
    (inside:∀x,(blocks G).val.r (p x) x) : p∈finiteAgreementClosure G := by
  intro S
  obtain ⟨h,_,eq⟩ := interpolate G (blocks G).val (fun {_ _} h=>h) p inside S
  exact ⟨h.val,h.property,eq⟩

omit [DecidableEq α] in
private theorem same_class_extended (D:Setoid α) (b:Quotient D)
    (p:Equiv.Perm (OccupiedSetPattern.cells (Quotient.mk D) b)) (x:α) :
    D.r (p.viaEmbedding (Function.Embedding.subtype _) x) x := by
  let C:=OccupiedSetPattern.cells (Quotient.mk D) b
  let e:=Function.Embedding.subtype (·∈C)
  by_cases ok:x∈C
  · let t:C:=⟨x,ok⟩
    have inC:D.r (p t).val x:=Quotient.exact ((p t).property.trans (show Quotient.mk D x=b from ok).symm)
    exact (congrArg (fun z=>D.r z x) (p.viaEmbedding_apply e t)).mpr inC
  · have off:x∉Set.range e:=by rintro ⟨y,eq⟩; exact ok (eq ▸ y.property)
    exact (congrArg (fun z=>D.r z x) (p.viaEmbedding_apply_of_notMem e x off)).mpr (D.refl x)

/-- Realise any requested full permutation on one genuine transposition block,
fixing its entire complement, in the closed original group. -/
theorem supported_on_canonical_fibre (G:Subgroup (Equiv.Perm α)) (closed:finiteAgreementClosure G=G)
    (b:Quotient (blocks G).val) (p:Equiv.Perm (OccupiedSetPattern.cells (Quotient.mk (blocks G).val) b)) :
    p.viaEmbedding (Function.Embedding.subtype _)∈G :=
  (show finiteAgreementClosure G≤G from closed.le)
    (contains_all_block_permutations G _ (same_class_extended (blocks G).val b p))

#print axioms interpolate
#print axioms contains_all_block_permutations
#print axioms supported_on_canonical_fibre
end IntrinsicTranspositions
end KiwiLean.R418
