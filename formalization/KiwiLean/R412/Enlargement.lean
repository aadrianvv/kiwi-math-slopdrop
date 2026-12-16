import KiwiLean.R412.CommonLift

/-!
# R412: the coherent final size bound

On a nonexceptional label, quotient comparison at each level
controls both nets on every copy of a *common* lift. Normalizing
by b pays for its active copies only once. The radial bound is
charged against the floor one in the observed size.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Charts

variable {X I E : Type*} {M N m : ℕ} {Q : Charts X E} {C : Clock X I M N m}
  {W : History X M} {D : PseudoMetricSpace X} {G : Finset E} {x y : X} {i : I} {j : ℕ}

theorem loss_ge (Q : Charts X E) {b : ℝ} (hb : 1 ≤ b) : 1 ≤ Q.loss b := by
  unfold loss
  linarith [one_le_mul_of_one_le_of_one_le Q.hn hb,Q.hd]

theorem normalized {b r : ℝ} (hb : 0 < b) (hc : (G.card : ℝ) ≤ b) (hr : 0 ≤ r)
    {f : E → ℝ} (hf : ∀ u ∈ G, f u ≤ r) : (∑ u ∈ G, f u)/b ≤ r := by
  apply (div_le_iff₀' hb).mpr
  have he := sum_le_card_nsmul G f r hf
  rw [nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right hc hr)

theorem Lift.radial_le (L : Q.Lift C G x y) (H : C.Input) :
    Q.radial_cost C G x y ≤ Q.span :=
  normalized (zero_lt_one.trans_le H.hb) L.count Q.hd L.radial

variable [Fintype X] [DecidableEq X]

theorem Lift.level_le (L : Q.Lift C G x y) (H : C.Input) (HW : C.Complete W) (V : Q.Valid C)
    (hi : ¬Q.wraps C i) (hx : x ∈ C.labels.points i) (hy : y ∈ C.labels.points i)
    (hj : j ≤ N) : Q.cost C G x y j ≤ 2*Q.norm*(C.b*size (C.delta W N) (C.labels.points i)) := by
  let d := size (C.delta W N) (C.labels.points i)
  have hd : 0 < d := zero_lt_one.trans_le (one_le_size ..)
  have hb := zero_lt_one.trans_le H.hb
  have hn := zero_lt_one.trans_le Q.hn
  apply normalized hb L.count (by positivity)
  intro u hu
  have he (a : Bool) : ((Q.lane j u a).net C.labels C.K).peak x y ≤ 2*Q.norm*(C.b*d) := by
    refine le_trans (Lane.peak_le_spread (P := Q.lane j u a) (A := C.labels) (i := i)
      (clipped_mem hx (L.support j hj u hu a).1) (clipped_mem hy (L.support j hj u hu a).2) C.K) ?_
    apply (V.lanes j hj u a).no_wrap H.hb (fun h => hi ⟨j,hj,u,a,h⟩) hd.le
    intro l hl r hr
    exact ((C.level W j).controls (W.colors j) C.labels W.tower.fallback
      (Parameters.theta M C.b) C.threshold (C.s j) l r).2.1.trans
        ((HW.dominated hj l r).trans (le_size _ hl hr))
  exact max_le (he false) (he true)

theorem Coherent.enlargement (L : Q.Coherent C W D) (H : C.Input) (HW : C.Complete W)
    (V : Q.Valid C) (hi : i ∈ C.labels.labels) (hg : ¬Q.wraps C i) :
    size D (C.labels.points i) ≤ Q.loss C.b * size (C.delta W N) (C.labels.points i) := by
  let d := size (C.delta W N) (C.labels.points i)
  have hd : 1 ≤ d := one_le_size ..
  have hd' := zero_lt_one.trans_le hd
  have hb := zero_lt_one.trans_le H.hb
  have hn := zero_lt_one.trans_le Q.hn
  have hl := Q.loss_ge H.hb
  have hr : Q.span ≤ Q.loss C.b * d := by
    have hh := le_mul_of_one_le_right Q.hd hd
    unfold loss
    rw [add_mul]
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  apply size_le (one_le_mul_of_one_le_of_one_le hl hd)
  intro x hx y hy
  obtain ⟨G,hG,hxy⟩ := L.shared i hi x hx y hy
  refine hxy.trans (max_le ((le_size _ hx hy).trans (le_mul_of_one_le_left hd'.le hl))
    (max_le ?_ ((hG.radial_le H).trans hr)))
  apply peak_le (mul_nonneg (zero_le_one.trans hl) hd'.le)
  intro j hj
  apply (hG.level_le H HW V hg hx hy (Nat.le_of_lt_succ (mem_range.mp hj))).trans
  change 2*Q.norm*(C.b*d) ≤ Q.loss C.b*d
  unfold loss
  rw [add_mul,← mul_assoc]
  exact le_add_of_nonneg_right (mul_nonneg Q.hd hd'.le)

end KiwiLean.R412.Bump.Charts
