import KiwiLean.R412.OrientedEstimate

/-!
# R412: the large-gap axis shared by two actual memberships

A short edge cannot incur the threshold. On a long edge, the tag
of the other point is either this tag or the opposite one. If it
is opposite, no other base name is shared. Otherwise the large gap
ensures the forbidden-set test on every competing channel.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (A : C.Axes)
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ) {l : L} {x y : X}

namespace Catalogue.Axes

variable {e : E} (U : R.Pins)

include A

theorem share_long (H : R.LocalTests) (hx : R.plan.incident x e) (hy : R.plan.incident y e)
    (hg : 10000*R.D ≤ (R.ruler e).ρ y - (R.ruler e).ρ x) :
    ∃ l k, R.plan.long l = e ∧ R.plan.long k = e ∧
      R.atlas.graph.src l = R.atlas.tag x ∧ R.atlas.graph.src k = R.atlas.tag y ∧
      (k = l ∨ k = R.atlas.rev l) := by
  rcases H.situated e with ⟨l,he,_,_,hp⟩|⟨c,hc,_⟩
  · have hh := (R.plan.reverse l).trans he
    rcases hp _ (H.incidence.covers _ _ hx) with ht|ht <;>
      rcases hp _ (H.incidence.covers _ _ hy) with hu|hu
    · exact ⟨l,l,he,he,ht.symm,hu.symm,.inl rfl⟩
    · exact ⟨l,R.atlas.rev l,he,hh,ht.symm,(R.atlas.src_rev _).trans hu.symm,.inr rfl⟩
    · exact ⟨R.atlas.rev l,l,hh,he,(R.atlas.src_rev _).trans ht.symm,hu.symm,
        .inr (R.atlas.rev_rev _).symm⟩
    exact ⟨R.atlas.rev l,R.atlas.rev l,hh,hh,(R.atlas.src_rev _).trans ht.symm,
      (R.atlas.src_rev _).trans hu.symm,.inl rfl⟩
  have hh := A.short c e hc
  linarith [(R.ruler e).hd,((R.ruler e).bounds y).2,((R.ruler e).bounds x).1]

omit [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] in
theorem gap_test (hx : R.plan.incident x e) (hy : R.plan.incident y e)
    (hg : 10000*R.D ≤ (R.ruler e).ρ y - (R.ruler e).ρ x) : R.RawGap e x y := by
  by_cases hu : R.aux x
  · exact .inl hu
  by_cases hv : R.aux y
  · exact .inr (.inl hv)
  right; right
  rw [A.direct _ _ hu hx,A.direct _ _ hv hy,abs_sub_comm]
  exact hg.trans (le_abs_self _)

omit [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] in
theorem gap_remote (b : Bool)
    (hg : let e := R.plan.long l; let r := R.ruler e
      10000*R.D ≤ along b (r.ρ r.right) (r.ρ y) - along b (r.ρ r.right) (r.ρ x))
    (hr : ¬R.remote l x) : A.reverse l = b ∧ R.remote l y := by
  let r := R.ruler (R.plan.long l)
  have he := A.ends l
  dsimp only at he
  unfold remote at hr ⊢
  dsimp only at hg hr ⊢
  rw [he] at hr ⊢
  have h₀ := (r.bounds x).1
  have h₁ := (r.bounds x).2
  have h₂ := (r.bounds y).1
  have h₃ := (r.bounds y).2
  have h₄ := r.origin
  unfold r at h₀ h₁ h₂ h₃ h₄
  cases b <;> cases hv : A.reverse l <;>
    simp only [hv,along,Bool.false_eq_true,ite_true,ite_false,true_and] at hg hr ⊢
  · exact le_abs.mpr (.inl (by linarith))
  · exact (hr (le_abs.mpr (.inr (by linarith)))).elim
  · exact (hr (le_abs.mpr (.inl (by linarith)))).elim
  exact le_abs.mpr (.inr (by linarith))

theorem shield (H : R.LocalTests) (hl : R.atlas.graph.src l = R.atlas.tag x)
    (ht : R.atlas.graph.src l = R.atlas.tag y ∨ R.atlas.graph.dst l = R.atlas.tag y)
    (b : Bool) (hg : let e := R.plan.long l; let r := R.ruler e
      10000*R.D ≤ along b (r.ρ r.right) (r.ρ y) - along b (r.ρ r.right) (r.ρ x))
    (hr : ¬R.remote l x) :
    A.reverse l = b ∧ ∀ f, R.plan.incident x f → f ≠ R.plan.long l → y ∈ R.forbidden f := by
  obtain ⟨ho,hu⟩ := A.gap_remote b hg hr
  refine ⟨ho,fun f hf hn => ?_⟩
  rcases ht with ht|ht
  · exact R.mem_forbidden.mpr (.inr (.inr ⟨l,ht,hn,hu⟩))
  exact H.foreign_forbidden (l := l) ⟨hl,ht⟩
    (fun h => A.distinct l (hl.trans (h.trans ht.symm))) hf hn

theorem shared_charge (H : R.LocalTests) (T : R.Trial) {k : L}
    (hl : R.atlas.graph.src l = R.atlas.tag x) (hk : R.atlas.graph.src k = R.atlas.tag y)
    (hs : k = l ∨ k = R.atlas.rev l)
    (hg : 10000*R.D ≤ (R.ruler (R.plan.long l)).ρ y - (R.ruler (R.plan.long l)).ρ x) :
    pdist T.D x y ≤ T.price l x + T.price k y +
      (T.Bscore (R.plan.long l) y - T.Bscore (R.plan.long l) x) := by
  have h₁ : R.atlas.graph.src l = R.atlas.tag y ∨ R.atlas.graph.dst l = R.atlas.tag y := by
    rcases hs with rfl|rfl
    · exact .inl hk
    exact .inr ((R.atlas.src_rev _).symm.trans hk)
  have hi : R.plan.incident y (R.plan.long l) := by
    rcases h₁ with ht|ht
    · exact outward ht
    rw [← R.plan.reverse l]
    exact outward ((R.atlas.src_rev _).trans ht)
  have hu := A.gap_test (outward hl) hi hg
  have hd := (R.ruler (R.plan.long l)).hd
  have hxy : (R.ruler (R.plan.long l)).ρ x + 10*R.D < (R.ruler (R.plan.long l)).ρ y := by linarith
  have hh : T.Bscore (R.plan.long l) x ≤ T.Bscore (R.plan.long l) y :=
    sub_nonneg.mp ((pdist_nn ..).trans (T.O.score_incr (e := R.plan.long l)
      H.T_large.1 (.inr (.inr hxy)) none))
  rw [← abs_of_nonneg (sub_nonneg.mpr hh),abs_sub_comm]
  rcases hs with rfl|rfl
  · exact T.stay_price H hl (hl.symm.trans hk) hu
  exact T.hop_price H ⟨hl,(R.atlas.src_rev _).symm.trans hk⟩ hu

end Catalogue.Axes
end KiwiLean.R412.Routing.Scheme
