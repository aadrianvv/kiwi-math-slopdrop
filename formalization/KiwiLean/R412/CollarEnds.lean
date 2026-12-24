import KiwiLean.R412.GateSample

/-!
# R412: the nominal endpoints of a shared channel

If two distinct tags meet an active link, its support cannot
come from a single short tree. Simplicity of the tagged atlas
identifies the link up to reversal and hence both ruler ends.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)

def Collars := ∀ x y, gd R.graph x y ≤ 2*R.radius → R.atlas.tag x ≠ R.atlas.tag y →
    ∀ l, R.atlas.path x y (.single l) → R.remote l x ∧ R.remote (R.atlas.rev l) x

variable {R} (H : R.LocalTests) {l : L} {x y : X}

include H

theorem LocalTests.pair_ends (hne : R.atlas.tag x ≠ R.atlas.tag y)
    (hp : R.atlas.path x y (.single l)) : R.gateEnds l := by
  have hx : x ∈ R.support (R.plan.long l) :=
    H.incidence.covers x _ (.inr ⟨l,mem_filter.mpr ⟨mem_univ _,hp.1⟩,rfl⟩)
  have hy : y ∈ R.support (R.plan.long l) :=
    H.incidence.covers y _ (.inr ⟨R.atlas.rev l,mem_filter.mpr
      ⟨mem_univ _,(R.atlas.src_rev l).trans hp.2⟩,R.plan.reverse l⟩)
  rcases H.situated (R.plan.long l) with ⟨k,_,hu,hv,hs⟩|⟨c,_,hs⟩
  · rcases hs x hx with hx|hx <;> rcases hs y hy with hy|hy
    · exact (hne (hx.trans hy.symm)).elim
    · have he := R.atlas.simple l k (hp.1.trans hx) (hp.2.trans hy)
      subst k
      exact .inl ⟨hu,hv⟩
    · have he := R.atlas.simple (R.atlas.rev l) k
        ((R.atlas.src_rev _).trans (hp.2.trans hy)) ((R.atlas.dst_rev _).trans (hp.1.trans hx))
      subst k
      exact .inr ⟨hv.trans (congrArg R.atlas.gate (R.atlas.rev_rev l)),hu⟩
    · exact (hne (hx.trans hy.symm)).elim
  exact (hne ((hs x hx).trans (hs y hy).symm)).elim

end KiwiLean.R412.Routing.Scheme
