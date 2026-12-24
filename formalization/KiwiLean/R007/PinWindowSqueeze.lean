import KiwiLean.R007.WindowLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! An elementary pin-window prefactor theorem. Two fixed macroscopic
barriers bound the normalization; log-concavity then squeezes arbitrarily
small pins uniformly in the length of the interval. No rate of convergence,
derivative of a pin density or measure-zero conditioning is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology
theorem two_anchor_gap {f : ℝ → ℝ} (mono : Monotone f) {m M ε u c : ℝ}
    (hm : 0 < m) (hc : 0 < c) (lower : m ≤ c*f (-1)) (upper : c*f 1 ≤ M)
    (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hu : 0 ≤ u)
    (pl : f (-1)^u * f ε^(1-u) ≤ f (-ε)) :
    c*f ε - c*f (-ε) ≤ M*(1-exp (-u*(log M-log m))) := by
  have ha : 0 < f (-1) := pos_of_mul_pos_right (hm.trans_le lower) hc.le
  have hp : 0 < f ε := ha.trans_le (mono (by linarith))
  have hn : 0 < f (-ε) := ha.trans_le (mono (by linarith))
  have hM : 0 < M := (mul_pos hc (ha.trans_le (mono (by norm_num)))).trans_le upper
  have hupp : c*f ε ≤ M := (mul_le_mul_of_nonneg_left (mono he₁) hc.le).trans upper
  have L := log_le_log (mul_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos hp _)) pl
  rw [log_mul (rpow_pos_of_pos ha _).ne' (rpow_pos_of_pos hp _).ne',
    log_rpow ha,log_rpow hp] at L
  have l := log_le_log hm lower
  have r := log_le_log (mul_pos hc hp) hupp
  rw [log_mul hc.ne' ha.ne'] at l
  rw [log_mul hc.ne' hp.ne'] at r
  have R : log (f ε) - u*(log M-log m) ≤ log (f (-ε)) := by
    nlinarith only [L,mul_le_mul_of_nonneg_left (show log (f ε)-log (f (-1)) ≤ log M-log m by linarith) hu]
  have E := Real.exp_le_exp.mpr R
  rw [sub_eq_add_neg,exp_add,exp_log hp,exp_log hn] at E
  rw [← neg_mul] at E
  have R₀ : m ≤ M := lower.trans ((mul_le_mul_of_nonneg_left (mono (by norm_num)) hc.le).trans upper)
  have nexp : 0 ≤ 1-exp (-u*(log M-log m)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by
    have H := log_le_log hm R₀
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (sub_nonneg.mpr H)))
  calc
    c*f ε - c*f (-ε) ≤ (c*f ε)*(1-exp (-u*(log M-log m))) := by
      have := mul_le_mul_of_nonneg_left E hc.le
      nlinarith only [this]
    _ ≤ _ := mul_le_mul_of_nonneg_right hupp nexp

theorem macro_anchor_transfer
    {F : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {L U : ℕ → ℝ → ℝ} {c d u ε : ℕ → ℝ} {m M : ℝ}
    (hm : 0 < m) (ha : ∀ᶠ t in atTop, 0 < a t)
    (mono : ∀ᶠ t in atTop, Monotone (F t))
    (anchors : ∀ᶠ t in atTop, m ≤ a t * F t (-1) ∧ a t * F t 1 ≤ M)
    (he : ∀ n, 0 ≤ ε n ∧ ε n ≤ 1) (hu : ∀ n, 0 ≤ u n)
    (hz : Tendsto u atTop (𝓝 0))
    (pl : ∀ n, ∀ᶠ t in atTop, F t (-1)^(u n) * F t (ε n)^(1-u n) ≤ F t (-(ε n)))
    (boxes : ∀ n, ∀ᶠ t in atTop, a t * F t (-(ε n)) ≤ L n t ∧
      L n t ≤ a t * F t 0 ∧ a t * F t 0 ≤ U n t ∧ U n t ≤ a t * F t (ε n))
    (lo : ∀ n, Tendsto (L n) atTop (𝓝 (c n))) (hi : ∀ n, Tendsto (U n) atTop (𝓝 (d n))) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun t => a t * F t 0) atTop (𝓝 C) := by
  have pos : 0 < c 0 := hm.trans_le <| ge_of_tendsto (lo 0) <| by
    filter_upwards [anchors,ha,mono,boxes 0] with t anc ap mon box
    apply anc.1.trans
    exact (mul_le_mul_of_nonneg_left (mon (by linarith [(he 0).2] : (-1:ℝ) ≤ -(ε 0))) ap.le).trans box.1
  apply narrow_windows (fun n => (boxes n).mono (fun _ b => ⟨b.2.1,b.2.2.1⟩)) lo hi pos
  let V := fun n => M*(1-exp (-(u n)*(log M-log m)))
  have gap (n : ℕ) : d n - c n ≤ V n := by
    apply le_of_tendsto_of_tendsto ((hi n).sub (lo n)) (tendsto_const_nhds (x:=V n))
    filter_upwards [anchors,ha,mono,boxes n,pl n] with t anc ap mon box hpl
    have H := two_anchor_gap mon hm ap anc.1 anc.2 (he n).1 (he n).2 (hu n) hpl
    exact (sub_le_sub box.2.2.2 box.1).trans H
  have hV : Tendsto V atTop (𝓝 0) := by
    have E := Real.continuous_exp.continuousAt.tendsto.comp (hz.neg.mul_const (log M-log m))
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [V,Function.comp_def] using (one.sub E).const_mul M
  intro r hr
  obtain ⟨n,hn⟩ := (hV.eventually (gt_mem_nhds hr)).exists
  exact ⟨n,(gap n).trans_lt hn⟩
#print axioms two_anchor_gap
#print axioms macro_anchor_transfer
end KiwiLean.R007.Gaussian
