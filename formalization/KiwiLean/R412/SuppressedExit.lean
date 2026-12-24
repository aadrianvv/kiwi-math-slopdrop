import KiwiLean.R412.ChoiceTrip

/-!
# R412: the competing sides of a remote link

On a singleton panel both sides are empty. Otherwise the far side
is empty and every competing name gets deterministic value at its
gate and zero perturbation by the explicit forbidden-set test.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Panel
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {c : B} (P : R.Panel c) (T : R.Trial) (H : R.LocalTests) (U : R.Pins)
  (W : Series T.D (levels (Fintype.card X)) R.M) (σ : Grid X E R.b)
  {l : L} {x : X}

include U

theorem suppressed_exit (g : P.F) (ht : R.atlas.tag x = c)
    (hl : R.atlas.graph.src l = R.atlas.tag x) (hr : R.remote l x) :
    ∃ e, P.S.name e = R.plan.long l ∧
      ∀ b, (P.tree T H).suppressed e b (P.values T H W σ x) := by
  let Q := P.tree T H
  let M := P.margins T H
  have htie := U.tie l x hl hr
  by_cases hn : ∀ f, P.S.name f = R.plan.long l
  · refine ⟨g,hn g,fun b f hf => ?_⟩
    have hh := P.S.name.injective ((hn f).trans (hn g).symm)
    subst f
    have hu := hf.1
    have hv := hf.2
    rw [Q.start] at hu
    rw [Q.finish] at hv
    have := hu.trans hv.symm
    contradiction
  obtain ⟨k,hk⟩ := not_forall.mp hn
  obtain ⟨e,he,hp⟩ := (P.S.gates T H R.amp M (Trial.positive_amp H)).endTest
    l (hl.trans ht) k hk
  refine ⟨e,he,fun b f hf => ?_⟩
  cases b
  · have hne : P.S.name f ≠ R.plan.long l := by
      intro h
      have hh := P.S.name.injective (h.trans he.symm)
      subst f
      have hu := hf.2
      rw [Q.finish] at hu
      contradiction
    have hh := hp.rise (T.amp_pos W).le f x
    have hs := T.pinned_score H htie (P.S.name f) (P.S.active x ht f) hne hl
    change |Q.directed ((P.fields T H W).initial x) (Q.u e) f| =
      R.amp * |T.Bscore (P.S.name f) x - T.Bscore (P.S.name f) (R.atlas.gate l)| at hh
    rw [hs,sub_self,abs_zero,mul_zero] at hh
    have hz : x ∈ (P.fields T H W).forbidden f :=
      R.mem_forbidden.mpr (.inr (.inr ⟨l,hl,hne,hr⟩))
    change Q.directed ((P.fields T H W).scores x σ) (Q.u e) f = 0
    unfold SplitTree.directed
    erw [(P.fields T H W).forbidden_zero hz σ]
    exact abs_eq_zero.mp hh
  exact (hp.no_far _ hf).elim

end KiwiLean.R412.Routing.Scheme.Panel
