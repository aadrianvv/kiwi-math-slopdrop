module

public import KiwiLean.Wave44_5Support.Wave44_5AnalyticBase

@[expose] public section

open scoped Topology
open Filter Set
namespace KiwiLean.Wave44_5

def levelDomain (q k : ℕ) (z : ℂ) : Prop := (q:ℝ)*‖z^((2:ℕ)^k)‖ < 1

noncomputable def extension (q : ℕ) : ℕ → ℂ → ℂ
  | 0 => wordSeries q
  | k+1 => fun z => ((q:ℂ)*z - extension q k (z^2)) / (1-(q:ℂ)*z)

theorem level_zero (q : ℕ) (z : ℂ) :
    levelDomain q 0 z ↔ (q:ℝ)*‖z‖ < 1 := by simp [levelDomain]

theorem level_succ (q k : ℕ) (z : ℂ) :
    levelDomain q (k+1) z ↔ levelDomain q k (z^2) := by
  simp only [levelDomain,pow_succ',pow_mul]

theorem level_domain_mono {q k : ℕ} (hq : 1 ≤ q) {z : ℂ}
    (h : levelDomain q k z) : levelDomain q (k+1) z := by
  have H : (1:ℝ) ≤ q := by exact_mod_cast hq
  let r := ‖z^((2:ℕ)^k)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr : r < 1 := by
    change (q:ℝ)*r < 1 at h
    exact (le_mul_of_one_le_left hr0 H).trans_lt h
  unfold levelDomain
  rw [pow_succ,pow_mul,norm_pow]
  change (q:ℝ)*r^2 < 1
  calc
    _ ≤ (q:ℝ)*r := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_two]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.le hr0
    _ < _ := h

theorem level_domain_mono' {q i j : ℕ} (hq : 1 ≤ q) (hij : i ≤ j) {z : ℂ}
    (h : levelDomain q i z) : levelDomain q j z := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact level_domain_mono hq ih

theorem denominator_ne_zero {q : ℕ} {z : ℂ} (h : (q:ℝ)*‖z‖ < 1) :
    1-(q:ℂ)*z ≠ 0 := by
  intro H
  have H' := congrArg norm (sub_eq_zero.mp H)
  simp at H'
  linarith

theorem extension_succ_eq {q : ℕ} (hq : 1 ≤ q) (k : ℕ) (z : ℂ)
    (H : levelDomain q k z) : extension q (k+1) z = extension q k z := by
  induction k generalizing z with
  | zero =>
    have H' := (level_zero q z).mp H
    change ((q:ℂ)*z-wordSeries q (z^2))/(1-(q:ℂ)*z) = wordSeries q z
    apply (div_eq_iff (denominator_ne_zero H')).mpr
    simpa only [mul_comm (wordSeries q z) (1-(q:ℂ)*z)] using (wordSeries_functional q hq z H').symm
  | succ k ih =>
    change ((q:ℂ)*z-extension q (k+1) (z^2))/(1-(q:ℂ)*z) =
      ((q:ℂ)*z-extension q k (z^2))/(1-(q:ℂ)*z)
    rw [ih (z^2) ((level_succ q k z).mp H)]

theorem extension_eq_on_smaller {q i j : ℕ} (hq : 1 ≤ q) (hij : i ≤ j)
    (z : ℂ) (h : levelDomain q i z) : extension q j z = extension q i z := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [extension_succ_eq hq j z (level_domain_mono' hq hij h),ih]

theorem some_level_of_norm_lt_one (q : ℕ) (hq : 0 < q) (z : ℂ) (hz : ‖z‖ < 1) :
    ∃ k, levelDomain q k z := by
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide))
  have HH := H.eventually_lt_const (show 0 < (q:ℝ)⁻¹ by positivity)
  obtain ⟨k,hk⟩ := HH.exists
  refine ⟨k,?_⟩
  rw [levelDomain,norm_pow,mul_comm,← lt_div_iff₀ hqp,one_div]
  exact hk

noncomputable def fullExtension (q : ℕ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ k, levelDomain q k z then extension q (Nat.find h) z else 0

theorem fullExtension_eq_level {q : ℕ} (hq : 1 ≤ q) {k : ℕ} {z : ℂ}
    (hk : levelDomain q k z) : fullExtension q z = extension q k z := by
  classical
  have h : ∃ k, levelDomain q k z := ⟨k,hk⟩
  rw [fullExtension,dite_eq_left h]
  exact (extension_eq_on_smaller hq (Nat.find_min' h hk) z (Nat.find_spec h)).symm

theorem fullExtension_agrees_locally {q : ℕ} (hq : 1 ≤ q) {k : ℕ} {z : ℂ}
    (hk : levelDomain q k z) : fullExtension q =ᶠ[𝓝 z] extension q k := by
  have hC : ContinuousAt (fun w : ℂ => (q:ℝ)*‖w^((2:ℕ)^k)‖) z := by fun_prop
  have H : (fun w : ℂ => (q:ℝ)*‖w^((2:ℕ)^k)‖) z < 1 := hk
  filter_upwards [hC.eventually_lt continuousAt_const H] with w hw
  exact fullExtension_eq_level hq hw

#print axioms fullExtension_eq_level
#print axioms fullExtension_agrees_locally
end KiwiLean.Wave44_5
