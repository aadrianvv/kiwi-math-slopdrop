import KiwiLean.P25a.Classes

/-! Residuals are functorial under conjugation by permutations, including
transport between different supported groups or finite parameter sets. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α ι : Type*} {G H K : GroupOn α} {X : Set α}

theorem residual_conj (cl : Closed H) (g : Equiv.Perm α)
    (sub : ∀ f ∈ H, g*f*g⁻¹ ∈ G) {f : Equiv.Perm α} (hf : f ∈ residual H) :
    g*f*g⁻¹ ∈ residual G := by
  rw [residual,Subgroup.mem_sInf]
  intro K hK
  change Stage G K at hK
  let c := (MulAut.conj g).toMonoidHom
  have stage : Stage H (H ⊓ K.comap c) := by
    refine ⟨inf_le_left,cl.inf ?_,?_,?_⟩
    · apply le_antisymm _ (le_finiteAgreementClosure _)
      intro a ha
      rw [Subgroup.mem_comap,← hK.closed]
      intro T
      obtain ⟨b,hb,e⟩ := ha (T.map g.symm.toEmbedding)
      refine ⟨c b,hb,?_⟩
      intro x hx
      exact congrArg g (e (g.symm x) (mem_map_of_mem g.symm.toEmbedding hx))
    · intro a ha b hb
      refine ⟨H.mul_mem (H.mul_mem ha hb.1) (H.inv_mem ha),?_⟩
      change c (a*b*a⁻¹) ∈ K
      rw [map_mul,map_mul,map_inv]
      exact hK.normal _ (sub a ha) _ hb.2
    · obtain ⟨_,d,hd⟩ := hK.few
      apply few_of_code (fun a : H => d ⟨c a,sub _ a.property⟩)
      intro a b e
      refine ⟨H.mul_mem a.property (H.inv_mem b.property),?_⟩
      change c (a.val * b.val⁻¹) ∈ K
      rw [map_mul,map_inv]
      exact hd _ _ e
  exact (Subgroup.mem_sInf.mp hf _ stage).2

theorem NormalIn.residual (h : NormalIn H G) (cl : Closed H) : NormalIn (residual H) G :=
  fun g hg _ hf => residual_conj cl g (h g hg) hf

def fix (G : GroupOn α) (S : Set α) : GroupOn α where
  carrier := {g | g ∈ G ∧ ∀ x ∈ S, g x = x}
  one_mem' := ⟨G.one_mem,fun _ _ => rfl⟩
  mul_mem' := fun {g f} hg hf =>
    ⟨G.mul_mem hg.1 hf.1,fun x hx => (congrArg g (hf.2 x hx)).trans (hg.2 x hx)⟩
  inv_mem' := by
    intro g hg
    refine ⟨G.inv_mem hg.1,?_⟩
    intro x hx
    exact g.symm_apply_eq.mpr (hg.2 x hx).symm

abbrev guard (G : GroupOn α) (F : Finset α) := fix G ↑F
abbrev support (G : GroupOn α) (X : Set α) := fix G Xᶜ
def Supported (G : GroupOn α) (X : Set α) := Oligo (support G X) X

theorem Closed.fix (h : Closed G) (S : Set α) : Closed (fix G S) := by
  apply le_antisymm _ (le_finiteAgreementClosure _)
  intro g hg
  constructor
  · rw [← h]
    intro T
    obtain ⟨f,hf,e⟩ := hg T
    exact ⟨f,hf.1,e⟩
  · intro x hx
    obtain ⟨f,hf,e⟩ := hg {x}
    exact (e x (mem_singleton_self x)).symm.trans (hf.2 x hx)

theorem Stable.normal (s : Stable G X) : NormalIn (support G X) G := by
  intro g hg f hf
  refine ⟨G.mul_mem (G.mul_mem hg hf.1) (G.inv_mem hg),?_⟩
  intro a ha
  have eq := hf.2 _ (s.compl _ (G.inv_mem hg) a ha)
  rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,eq]
  simp

theorem oligo_univ [Infinite α] (o : ∀ n, Finite (TupleOrbits G α n)) :
    Oligo G Set.univ := by
  apply Oligo.iff.mpr
  intro n
  let : Finite (Quotient (actionTupleSetoid G (Fin n))) := finite_assignment_orbits G _ (o _)
  apply finite_of_code _ (fun x => Quotient.mk (actionTupleSetoid G (Fin n)) (Subtype.val ∘ x))
  intro x y he
  obtain ⟨g,hg,_,e⟩ := Quotient.exact he
  exact ⟨g,hg,e⟩

theorem Oligo.guard (o : Oligo G X) (F : Finset α)
    (out : ∀ g ∈ G, ∀ a ∉ X, g a = a) : Oligo (guard G F) X := by
  classical
  apply Oligo.iff.mpr
  intro n
  let T := {a ∈ F | a ∈ X}
  let v (a : T) : X := ⟨a,(mem_filter.mp a.property).2⟩
  let : Finite (Quotient (orbit G X (T ⊕ Fin n))) := o.finite _
  apply finite_of_code _ (fun x => Quotient.mk (orbit G X (T ⊕ Fin n)) (Sum.elim v x))
  intro x y he
  obtain ⟨g,hg,d⟩ := Quotient.exact he
  refine ⟨g,⟨hg,?_⟩,fun i => d (Sum.inr i)⟩
  intro a ha
  by_cases h : a ∈ X
  · exact d (Sum.inl ⟨a,mem_filter.mpr ⟨ha,h⟩⟩)
  · exact out g hg a h

theorem Supported.guarded (o : Supported G X) (F : Finset α) :
    Oligo (support (guard G F) X) X := by
  have eq : support (guard G F) X = guard (support G X) F := by
    ext g
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [eq]
  exact Oligo.guard o F (fun _ hg => hg.2)

#print axioms residual_conj
#print axioms Supported.guarded
end KiwiLean.P25a
