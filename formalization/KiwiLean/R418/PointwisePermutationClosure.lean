import KiwiLean.R418.ActualOrbitExtension
import KiwiLean.R418.FinitePalette
import Mathlib.Topology.Constructions

/-! Finite-pattern agreement closure is literally the pointwise closure
on permutations of a discrete set. It preserves all finite marked orbit
tests, so moving a representative by the closed quotient group can be
implemented by one member of the actual image on the required finite list. -/
namespace KiwiLean.R418
open Finset Filter Set
open scoped Topology
variable {α : Type*}

def finiteAgreementClosure (H : Subgroup (Equiv.Perm α)) : Subgroup (Equiv.Perm α) where
  carrier := {g | ∀ S : Finset α, ∃ h ∈ H, ∀ x ∈ S, h x=g x}
  one_mem' := fun _ => ⟨1,H.one_mem,fun _ _=>rfl⟩
  mul_mem' {g h} hg hh S := by
    obtain ⟨a,ha,amove⟩ := hg (S.map h.toEmbedding)
    obtain ⟨c,hc,cmove⟩ := hh S
    exact ⟨a*c,H.mul_mem ha hc,fun x hx=>(congrArg a (cmove x hx)).trans (amove _ (mem_map_of_mem h.toEmbedding hx))⟩
  inv_mem' {g} hg S := by
    obtain ⟨h,hh,hm⟩ := hg (S.map g.symm.toEmbedding)
    refine ⟨h⁻¹,H.inv_mem hh,?_⟩
    intro x hx
    apply h.injective
    change h (h.symm x)=h (g.symm x)
    rw [h.apply_symm_apply]
    exact (g.apply_symm_apply x).symm.trans (hm (g.symm x) (mem_map_of_mem g.symm.toEmbedding hx)).symm

lemma le_finiteAgreementClosure (H : Subgroup (Equiv.Perm α)) : H≤finiteAgreementClosure H :=
  fun h hh _ => ⟨h,hh,fun _ _=>rfl⟩

/-- The ambient space here is the true product function space. Restricting
its closure to permutations is exactly relative pointwise convergence;
non-bijective limits are not added to the permutation group. -/
theorem finiteAgreementClosure_iff_pointwise [TopologicalSpace α] [DiscreteTopology α]
    (H : Subgroup (Equiv.Perm α)) (g : Equiv.Perm α) :
    g∈finiteAgreementClosure H ↔ (g : α→α)∈closure ((fun h : Equiv.Perm α => (h : α→α)) '' (H : Set (Equiv.Perm α))) := by
  constructor
  · intro approx
    apply mem_closure_iff_nhds.mpr
    intro s hs
    rw [nhds_pi,Filter.mem_pi'] at hs
    obtain ⟨I,U,hU,inside⟩ := hs
    obtain ⟨h,hh,hmove⟩ := approx I
    exact ⟨h,inside (fun x hx => (hmove x hx).symm ▸ mem_of_mem_nhds (hU x)),h,hh,rfl⟩
  · intro incl S
    let U : Set (α→α) := (S : Set α).pi (fun x=>{g x})
    have op : IsOpen U := isOpen_set_pi S.finite_toSet (fun _ _=>isOpen_discrete _)
    have atG : (g : α→α)∈U := fun _ _=>rfl
    obtain ⟨f,inU,⟨h,hh,he⟩⟩ := mem_closure_iff_nhds.mp incl U (op.mem_nhds atG)
    subst f
    exact ⟨h,hh,fun x hx=>inU x hx⟩

theorem match_finiteAgreementClosure_iff (H : Subgroup (Equiv.Perm α)) (D : Finset α)
    {τ : Type*} [Fintype τ] (x y : τ→α) :
    MatchOrbit (finiteAgreementClosure H) D x y ↔ MatchOrbit H D x y := by
  classical
  constructor
  · rintro ⟨g,hg,hfix,hmatch⟩
    obtain ⟨h,hh,move⟩ := hg (D ∪ univ.image x)
    exact ⟨h,hh,fun d hd=>(move d (mem_union_left _ hd)).trans (hfix d hd),
      fun j=>(move _ (mem_union_right _ (mem_image_of_mem x (mem_univ j)))).trans (hmatch j)⟩
  · rintro ⟨h,hh,fix,move⟩
    exact ⟨h,le_finiteAgreementClosure H hh,fix,move⟩

theorem finiteAgreement_tuple_setoid (H : Subgroup (Equiv.Perm α)) (n : ℕ) :
    MulAction.orbitRel (finiteAgreementClosure H) (Fin n ↪ α)=MulAction.orbitRel H (Fin n ↪ α) := by
  apply Setoid.ext
  intro x y
  constructor
  · rintro ⟨g,hg⟩
    have cl : MatchOrbit (finiteAgreementClosure H) ∅ (y : Fin n→α) x := ⟨g.val,g.property,by simp,fun i=>DFunLike.congr_fun hg i⟩
    obtain ⟨h,hh,_,move⟩ := (match_finiteAgreementClosure_iff H ∅ y x).mp cl
    exact ⟨⟨h,hh⟩,Function.Embedding.ext move⟩
  · rintro ⟨h,hh⟩
    exact ⟨⟨h.val,le_finiteAgreementClosure H h.property⟩,hh⟩

/-- Thus one can count with the closed quotient but align using actual
images, with no change in even one coefficient. -/
theorem finiteAgreement_count (H : Subgroup (Equiv.Perm α)) (n : ℕ) :
    Nat.card (TupleOrbits (finiteAgreementClosure H) α n)=Nat.card (TupleOrbits H α n) :=
  congrArg (fun r : Setoid (Fin n ↪ α) => Nat.card (Quotient r)) (finiteAgreement_tuple_setoid H n)

#print axioms finiteAgreementClosure_iff_pointwise
#print axioms match_finiteAgreementClosure_iff
#print axioms finiteAgreement_count
end KiwiLean.R418
