import KiwiLean.R552.UniformRigidity

/-!
# One power of the end-window size suffices for rigidity

For both fixed and varying defect s, the high-activity argument only
needs three small quantities at the fixed weight (1+s)^80.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace KiwiLean.R552
open Switch

theorem weighted_rigidity {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    {q d s : ℕ → ℕ} {z : ℕ → ℝ} (G : ∀ n, SimpleGraph (W n)) [∀ n, DecidableRel (G n).Adj]
    (hq : ∀ᶠ n in atTop, 0 < q n)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hn : ∀ᶠ n in atTop, Fintype.card (W n) = 2*q n*d n)
    (hr : ∀ᶠ n in atTop, (G n).IsRegularOfDegree (d n))
    (hz : ∀ᶠ n in atTop, 2*(d n:ℝ)/(12*(1+(s n:ℝ))^2) ≤ z n)
    (ht : Tendsto (fun n => (1+(s n:ℝ))^80 / (d n:ℝ)) atTop (𝓝 0))
    (hw : Tendsto (fun n => (1+(s n:ℝ))^80 * errorRatio (G n) (d n)) atTop (𝓝 0))
    (hD : Tendsto (fun n => (1+(s n:ℝ))^80 * logDiscrepancy (G n) (q n) (d n) (z n))
      atTop (𝓝 0))
    (hv : ∀ᶠ n in atTop, matchingCount (blockGraph (q n) (d n)) (q n*d n-s n) ≤
      matchingCount (G n) (q n*d n-s n)) :
    ∀ᶠ n in atTop, IsBlockUnion (G n) (q n) (d n) := by
  obtain ⟨C,hC,h⟩ := uniform_rigidity
  have hh {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {t : ℝ} (hp : 0 < t) :
      ∀ᶠ n in atTop, C^40 * f n ≤ t := by
    have hu := hf.const_mul (C^40)
    rw [mul_zero] at hu
    exact hu.eventually (ge_mem_nhds hp)
  filter_upwards [hq,hd,hn,hr,hz,hh ht zero_lt_one,hh hw (show (0:ℝ)<1/1000000 by norm_num),
    hh hD zero_lt_one,hv] with n hq' hd' hn' hr' hz' ht' hw' hD' hv'
  let H := 1 + (s n:ℝ)
  let P := C * H^2
  have he : 1 ≤ H := by unfold H; simp
  have hu : H ≤ H^2 := by simpa only [pow_one] using pow_le_pow_right₀ he (show 1 ≤ 2 by decide)
  have hc : C ≤ P := by
    exact (le_mul_of_one_le_right (by linarith only [hC]) (he.trans hu))
  have hk : 12*H^2 ≤ P := mul_le_mul_of_nonneg_right (by linarith only [hC]) (sq_nonneg _)
  have hh' : H ≤ 12*H^2 := by linarith only [hu,he]
  have hpow : P^40 = C^40 * H^80 := by unfold P; rw [mul_pow,← pow_mul]
  refine h (G n) hq' hn' hr' hc (hh'.trans hk)
    (he.trans hh') hk hz' ?_ ?_ ?_ hv'
  · rw [hpow]
    rw [← mul_div_assoc,div_le_iff₀ (show (0:ℝ) < d n by exact_mod_cast hd'),one_mul] at ht'
    exact ht'
  · rw [hpow,mul_comm, mul_assoc]
    exact hw'
  · rw [hpow,mul_comm, mul_assoc]
    exact hD'

#print axioms weighted_rigidity
end KiwiLean.R552
