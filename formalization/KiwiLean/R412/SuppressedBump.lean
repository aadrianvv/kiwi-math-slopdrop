import KiwiLean.R412.ClockHistory

/-!
# R412: the localized clocks cannot hide a tested score gap

At any level a bump changes by at most its full height. If both
sites were suppressed at that level the change is exactly zero.
The bound propagates through the real maximum update, including
the previous metric and both nested partitions.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Parameters Threshold

variable {X I : Type*} [Fintype X] {t : ℝ} {x z : X} {M N m : ℕ}

namespace Patch

variable {Y : Type*} (P : Patch X Y) (A : Family I X) (w : X) {θ s : ℝ}

theorem tested (hθ : 0 ≤ θ) (hs : 0 ≤ s) (B : ℝ) (j : Y) (ht : 0 ≤ t)
    (h : (x ∈ P.blocked ∧ z ∈ P.blocked) ∨ s*θ ≤ t) :
    |P.value A w θ B s j x - P.value A w θ B s j z| ≤ t := by
  rcases h with ⟨hx,hz⟩|h
  · rw [P.value_zero A w hθ hs B (.inr hx),P.value_zero A w hθ hs B (.inr hz),
      sub_self,abs_zero]
    exact ht
  have he (u) : P.value A w θ B s j u ≤ t :=
    (min_le_left ..).trans ((P.height_range A w hθ hs B j u).2.trans h)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (P.value_nn A w hθ hs B j z)).trans (he x),
    (sub_le_self _ (P.value_nn A w hθ hs B j x)).trans (he z)⟩

end Patch

namespace Clock

variable [DecidableEq X] {C : Clock X I M N m} {W : History X M}

theorem tested_level (H : C.Input) (ht : 0 ≤ t) {j : ℕ} (hj : j ≤ N)
    (hp : pdist (W.previous j) x z ≤ t) (hq : pdist (C.profile j) x z ≤ t)
    (hm : (x ∈ C.blocked j ∧ z ∈ C.blocked j) ∨ C.s j*theta M C.b ≤ t) :
    pdist (C.delta W j) x z ≤ t := by
  apply (update_le _ _ _).mpr
  refine ⟨hp,hq,?_⟩
  rintro ⟨u,i,v,k,a⟩
  exact ((C.level W j).patch (W.colors j) u i v k).tested C.labels W.tower.fallback
    (H.scales hj).theta_pos.le (H.hs j hj).le _ a ht hm

theorem tested_clock (H : C.Input) (HW : C.Complete W) (h0 : pdist (W.previous 0) x z = 0)
    (ht : 0 ≤ t) (hq : ∀ j ≤ N, pdist (C.profile j) x z ≤ t)
    (hm : ∀ j ≤ N, (x ∈ C.blocked j ∧ z ∈ C.blocked j) ∨ C.s j*theta M C.b ≤ t) :
    pdist (C.delta W N) x z ≤ t := by
  suffices hh : ∀ j ≤ N, pdist (C.delta W j) x z ≤ t from hh N le_rfl
  intro j hj
  induction j with
  | zero => exact tested_level H ht hj (h0.trans_le ht) (hq _ hj) (hm _ hj)
  | succ j ih =>
    refine tested_level H ht hj ?_ (hq _ hj) (hm _ hj)
    rw [HW.next j hj]
    exact ih (Nat.le_of_succ_le hj)

omit [Fintype X] [DecidableEq X] in
theorem Input.height_le (H : C.Input) {j : ℕ} (hj : j ≤ N) :
    C.s j*theta M C.b ≤ 8*C.b*clockV (C.s j) (lam M C.b) C.b := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast H.hm
  have hb := zero_lt_one.trans_le H.hb
  have hs := H.hs j hj
  have hl : 0 < lam M C.b := by unfold lam alpha; positivity
  have hv : 0 ≤ clockV (C.s j) (lam M C.b) C.b := by unfold clockV; positivity
  have he : C.s j*theta M C.b = clockV (C.s j) (lam M C.b) C.b / M := by
    unfold theta clockV
    ring
  rw [he]
  exact (div_le_self hv hm).trans (le_mul_of_one_le_left hv (by linarith [H.hb]))

end Clock
end KiwiLean.R412.Bump
