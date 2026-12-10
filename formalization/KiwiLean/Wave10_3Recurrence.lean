import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! Wave 10.3: convergence of the two-index zero-probability recurrence.
The probabilistic proof must establish the recurrence and its geometric cap
separately. -/
namespace KiwiLean.Wave10_3Recurrence

open Filter
open scoped Topology

theorem affine_recurrence_tendsto_zero_of_eventual
    (g : ℕ → ℕ → ℝ) (cap : ℕ → ℝ) (a : ℝ)
    (a₀ : 0 ≤ a) (a₁ : a < 1)
    (g₀ : ∀ n k, 0 ≤ g n k) (gc : ∀ n k, g n k ≤ cap k)
    (cap₀ : Tendsto cap atTop (𝓝 0))
    (rec : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      g (n+1) k ≤ a * g n k + (1-a) * g (n+1) (k+1) + ε) :
    ∀ k, Tendsto (fun n => g n k) atTop (𝓝 0) := by
  let L (k : ℕ) := limsup (fun n => g n k) atTop
  have bdd (k : ℕ) : IsBoundedUnder (· ≤ ·) atTop (fun n => g n k) :=
    ⟨cap k, by simpa only [eventually_map] using (Eventually.of_forall (fun n => gc n k) : ∀ᶠ n in atTop, g n k ≤ cap k)⟩
  have cob (k : ℕ) : IsCoboundedUnder (· ≤ ·) atTop (fun n => g n k) :=
    isCoboundedUnder_le_of_le atTop (fun n => g₀ n k)
  have Lc (k : ℕ) : L k ≤ cap k :=
    limsup_le_of_le (cob k) (Eventually.of_forall (fun n => gc n k))
  have Ls (k : ℕ) : L k ≤ L (k+1) := by
    have H : L k ≤ a * L k + (1-a) * L (k+1) := by
      apply le_of_forall_pos_le_add
      intro ε ε₀
      have half : 0 < ε/2 := by linarith
      have h₁ := eventually_lt_add_pos_of_limsup_le (bdd k) (le_refl (L k)) half
      have h₂ := (tendsto_add_atTop_nat 1).eventually
        (eventually_lt_add_pos_of_limsup_le (bdd (k+1)) (le_refl (L (k+1))) half)
      have bound : ∀ᶠ n in atTop, g (n+1) k ≤ a * L k + (1-a) * L (k+1) + ε := by
        filter_upwards [rec k (ε/2) half,h₁,h₂] with n hr h₁n h₂n
        change g n k < L k + ε/2 at h₁n
        change g (n+1) (k+1) < L (k+1) + ε/2 at h₂n
        have u := mul_le_mul_of_nonneg_left h₁n.le a₀
        have v := mul_le_mul_of_nonneg_left h₂n.le (sub_nonneg.mpr a₁.le)
        nlinarith
      apply limsup_le_of_le (cob k)
      obtain ⟨N,hN⟩ := eventually_atTop.mp bound
      exact eventually_atTop.mpr ⟨N+1, fun n hn => by
        cases n with
        | zero => omega
        | succ m => exact hN m (by omega)⟩
    by_contra! h
    have := mul_pos (show 0 < 1-a by linarith) (sub_pos.mpr h)
    nlinarith
  have Lm : Monotone L := monotone_nat_of_le_succ Ls
  intro k
  have L₀ : L k ≤ 0 := by
    by_contra! h
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp cap₀).2 (L k) h)
    exact (hN (max N k) (le_max_left _ _)).not_ge
      ((Lm (le_max_right _ _)).trans (Lc _))
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall (fun n => hl.trans_le (g₀ n k))
  · intro u hu
    exact eventually_lt_of_limsup_lt (L₀.trans_lt hu) (bdd k)

theorem affine_recurrence_tendsto_zero
    (g : ℕ → ℕ → ℝ) (err cap : ℕ → ℝ) (a : ℝ)
    (a₀ : 0 ≤ a) (a₁ : a < 1)
    (g₀ : ∀ n k, 0 ≤ g n k) (gc : ∀ n k, g n k ≤ cap k)
    (err₀ : Tendsto err atTop (𝓝 0)) (cap₀ : Tendsto cap atTop (𝓝 0))
    (rec : ∀ k, ∀ᶠ n in atTop,
      g (n+1) k ≤ a * g n k + (1-a) * g (n+1) (k+1) + err n) :
    ∀ k, Tendsto (fun n => g n k) atTop (𝓝 0) := by
  refine affine_recurrence_tendsto_zero_of_eventual g cap a a₀ a₁ g₀ gc cap₀ ?_
  intro k ε hε
  filter_upwards [rec k,(tendsto_order.mp err₀).2 ε hε] with n h hn
  exact h.trans (add_le_add le_rfl hn.le)

#print axioms affine_recurrence_tendsto_zero
end KiwiLean.Wave10_3Recurrence
