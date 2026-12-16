import KiwiLean.R412.GateSample

/-!
# R412: the deterministic price of leaving the local tree

Measure all the other incident scores from the junction used to
exit by a fixed long link. Empty sets cost zero. At a remote point
the pinning test gives zero on every competing edge. There is no
dependence on the choice or order of grid coefficients.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Trial
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  (T : R.Trial) (H : R.LocalTests) {l : L} {e : E} {x : X}

def price (l : L) (x : X) :=
  peak (univ.filter fun e => R.plan.incident x e ∧ e ≠ R.plan.long l)
    (fun e => |T.Bscore e x - T.Bscore e (R.atlas.gate l)|)

theorem price_ge (he : R.plan.incident x e) (hne : e ≠ R.plan.long l) :
    |T.Bscore e x - T.Bscore e (R.atlas.gate l)| ≤ T.price l x := by
  unfold price
  apply le_peak (a := e) (fun g => |T.Bscore g x - T.Bscore g (R.atlas.gate l)|)
  exact mem_filter.mpr ⟨mem_univ _,he,hne⟩

theorem price_nn (l : L) (x : X) : 0 ≤ T.price l x := by
  unfold price peak
  split
  · next h =>
    obtain ⟨e,he⟩ := h
    exact (abs_nonneg _).trans (le_sup' (fun g =>
      |T.Bscore g x - T.Bscore g (R.atlas.gate l)|) he)
  · exact le_rfl

theorem price_case (l : L) (x : X) :
    T.price l x = 0 ∨ ∃ e, R.plan.incident x e ∧ e ≠ R.plan.long l ∧
      T.price l x ≤ |T.Bscore e x-T.Bscore e (R.atlas.gate l)| := by
  rcases (T.price_nn l x).eq_or_lt with hh|hh
  · exact .inl hh.symm
  obtain ⟨e,he,hu⟩ := peak_witness hh (show T.price l x ≤ T.price l x from le_rfl)
  exact .inr ⟨e,(mem_filter.mp he).2.1,(mem_filter.mp he).2.2,hu⟩

include H

theorem price_zero (U : R.Pins) (hl : R.atlas.graph.src l = R.atlas.tag x)
    (h : R.remote l x) : T.price l x = 0 := by
  apply le_antisymm _ (T.price_nn ..)
  apply peak_le le_rfl
  intro e he
  obtain ⟨hi,hne⟩ := (mem_filter.mp he).2
  rw [T.pinned_score H (U.tie l x hl h) e hi hne hl,sub_self,abs_zero]

theorem side_price (hl : R.atlas.graph.src l = R.atlas.tag x)
    {t : E × X × X} (ht : t ∈ R.plan.side l x (R.atlas.gate l) ∨
      t ∈ R.plan.side l (R.atlas.gate l) x) :
    |T.Bscore t.1 t.2.1-T.Bscore t.1 t.2.2| ≤ T.price l x := by
  have hh {a b : X} (hm : t ∈ R.plan.side l a b) :
      R.plan.incident x t.1 ∧ t.1 ≠ R.plan.long l ∧
      t.2.1 = R.plan.project t.1 a ∧ t.2.2 = R.plan.project t.1 b := by
    obtain ⟨he,hx,hy⟩ := R.plan.mem_block.mp hm
    have hu : l ∈ StarData.outgoing R.atlas (R.atlas.graph.src l) :=
      mem_filter.mpr ⟨mem_univ _,rfl⟩
    refine ⟨?_,?_,hx,hy⟩
    · rw [StarPlan.incident,← hl]
      exact he.imp_right fun ⟨k,hk,h⟩ => ⟨k,(mem_erase.mp hk).2,h⟩
    intro hn
    rcases he with he|⟨k,hk,h⟩
    · exact H.incidence.fresh _ l hu (hn ▸ he)
    exact (mem_erase.mp hk).1 (H.incidence.injective _ (mem_erase.mp hk).2 hu (h.trans hn))
  rcases ht with ht|ht
  · obtain ⟨hi,hne,ha,hb⟩ := hh ht
    rw [ha,hb,T.projected_score H,T.projected_score H]
    exact T.price_ge hi hne
  obtain ⟨hi,hne,ha,hb⟩ := hh ht
  rw [ha,hb,T.projected_score H,T.projected_score H,abs_sub_comm]
  exact T.price_ge hi hne

end KiwiLean.R412.Routing.Scheme.Trial
