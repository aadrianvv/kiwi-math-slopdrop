import KiwiLean.P25a.SetGluing

/-! A common finite palette for all small guards. Normalize the parent
guard first. Its residual moves both child guards into one fixed finite set,
and only finitely many cuts are named by subsets of that set. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
open scoped Pointwise
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α}

theorem Oligo.stable_sets (o : Oligo G Set.univ) : Finite {X : Set α // Stable G X} := by
  let Q := Quotient (orbit G Set.univ Unit)
  let : Finite Q := o.finite _
  let f (X : {X : Set α // Stable G X}) (q : Q) := (q.out ()).val ∈ X.val
  apply Finite.of_injective f
  intro X Y e
  apply Subtype.ext
  ext a
  let t (_ : Unit) : (Set.univ : Set α) := ⟨a,Set.mem_univ _⟩
  let q : Q := Quotient.mk _ t
  obtain ⟨g,hg,d⟩ := Quotient.mk_out (s := orbit G Set.univ Unit) t
  have eq : g (q.out ()) = a := d ()
  rw [← eq,X.property.iff hg,Y.property.iff hg]
  exact Iff.of_eq (congrFun e q)

variable [DecidableEq α]

theorem Oligo.normalize [Infinite α] (o : Oligo G Set.univ) (k : ℕ) :
    ∃ U : Finset α, ∀ T : Finset α, T.card ≤ k → ∃ g ∈ G, g • T ⊆ U := by
  classical
  let Q := Quotient (orbit G Set.univ (Fin k))
  let : Finite Q := o.finite _
  let : Fintype Q := Fintype.ofFinite _
  let p (q : Q) (i : Fin k) := (q.out i).val
  let U := univ.biUnion (fun q => univ.image (p q))
  refine ⟨U,?_⟩
  intro T ht
  obtain ⟨S,sub,card⟩ := Infinite.exists_superset_card_eq T k ht
  let e := S.equivFinOfCardEq card
  let t (i : Fin k) : (Set.univ : Set α) := ⟨e.symm i,Set.mem_univ _⟩
  let q : Q := Quotient.mk _ t
  obtain ⟨g,hg,d⟩ := (orbit G Set.univ (Fin k)).symm (Quotient.mk_out t)
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_smul_finset.mp hx
  let i := e ⟨a,sub ha⟩
  refine mem_biUnion.mpr ⟨q,mem_univ _,mem_image.mpr ⟨i,mem_univ _,?_⟩⟩
  have eq : (t i).val = a := congrArg Subtype.val (e.symm_apply_apply _)
  exact (d i).symm.trans (congrArg g eq)

structure Palette (G : GroupOn α) (k : ℕ) where
  pool : Finset α
  place : Finset α → G
  compress : ∀ F : Finset α, F.card ≤ k → ∀ T : Finset α, T.card ≤ k+k →
    ∃ g ∈ residual (guard G ((place F).val • F)), g • T ⊆ pool

theorem Oligo.palette [Infinite α] [Countable α] (o : Oligo G Set.univ)
    (cl : Closed G) (k : ℕ) : Nonempty (Palette G k) := by
  classical
  obtain ⟨U,hu⟩ := o.normalize k
  have norm (F : Finset α) : ∃ g : G, F.card ≤ k → g.val • F ⊆ U := by
    by_cases h : F.card ≤ k
    · obtain ⟨g,hg,e⟩ := hu F h
      exact ⟨⟨g,hg⟩,fun _ => e⟩
    · exact ⟨1,fun e => (h e).elim⟩
  choose p eq using norm
  choose V hv using fun A : Finset α =>
    ((o.guard A (by simp)).residual (cl.fix _) (by simp)).normalize (k+k)
  refine ⟨U.powerset.biUnion V,p,?_⟩
  intro F hf T ht
  obtain ⟨g,hg,sub⟩ := hv ((p F).val • F) T ht
  exact ⟨g,hg,fun _ ha => mem_biUnion.mpr ⟨_,mem_powerset.mpr (eq F hf),sub ha⟩⟩

namespace Palette

variable {k : ℕ} (p : Palette G k)

def atGuard (F : Finset α) := (p.place F).val • F

abbrev Leaf := ↥p.pool.powerset
abbrev Cut := {X : Set α // Stable (guard G p.pool) X}
abbrev Instruction := p.Leaf × p.Leaf × p.Cut

theorem cut_finite (o : Oligo G Set.univ) : Finite p.Cut := (o.guard _ (by simp)).stable_sets

theorem named {E : Finset α} {X : Set α} (e : E ⊆ p.pool) (s : Stable (guard G E) X) :
    Stable (guard G p.pool) X := s.sub (fun _ hg => ⟨hg.1,fun a ha => hg.2 a (e ha)⟩)

end Palette

#print axioms Oligo.palette
#print axioms Palette.cut_finite
end KiwiLean.P25a
