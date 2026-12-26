import KiwiLean.R405.PrimitiveParametrization
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Find

/-! # R405: extracting the genuine primitive disk of a possibly branched germ

There is no choice of root or unproved change of complex variable in the factorization:
the grouped Taylor series has positive radius and represents the same germ through the
power map. The primitive multiplicity is chosen from the finite divisors of the first
degree, even when the second Taylor support is infinite or empty. -/

namespace KiwiLean.R405
open Set Filter Topology

/-- Power substitution in a one-variable holomorphic germ when every nonzero
Taylor coefficient has exponent divisible by b. -/
theorem analytic_power_factor {b : ℕ} (hb : 0 < b) {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hs : ∀ n : ℕ, p.coeff n ≠ 0 → b ∣ n) :
    ∃ G : ℂ → ℂ, HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ
      (fun j => p.coeff (b*j))) 0 ∧ (fun z => G (z^b)) =ᶠ[𝓝 0] f := by
  let G (w : ℂ) := ∑' n : ℕ, w^n * p.coeff (b*n)
  have he : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ => z^n*p.coeff n) (f z) := by
    simpa using (hasFPowerSeriesAt_iff.mp hp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  have hre (z : ℂ) (hz : ‖z‖ < r) :
      HasSum (fun n : ℕ => (z^b)^n * p.coeff (b*n)) (f z) := by
    have H := hball (by simpa only [dist_zero_right] using hz)
    have h0 : ∀ i : ℕ, i ∉ range (fun j : ℕ => b*j) → z^i*p.coeff i = 0 := by
      intro i hi
      have hi' : p.coeff i = 0 := by
        by_contra hn
        obtain ⟨j,hj⟩ := hs i hn
        exact hi ⟨j,hj.symm⟩
      simp [hi']
    have hrec := ((mul_right_injective₀ hb.ne').hasSum_iff h0).mpr H
    change HasSum (fun n : ℕ => z^(b*n) * p.coeff (b*n)) (f z) at hrec
    simpa only [pow_mul] using hrec
  refine ⟨G, hasFPowerSeriesAt_iff.mpr ?_, ?_⟩
  · apply Metric.eventually_nhds_iff.mpr
    refine ⟨r^b, pow_pos hr _, ?_⟩
    intro w hw
    obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w hb
    have hh : ‖z‖ < r := (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hb.ne').mp
      (by simpa only [dist_zero_right, norm_pow] using hw)
    simpa [G] using (hre z hh).summable.hasSum
  · apply Metric.eventually_nhds_iff.mpr
    refine ⟨r,hr,?_⟩
    exact fun z hz => (hre z (by simpa only [dist_zero_right] using hz)).tsum_eq

/-- The factor on both coordinates exists outright for any actual Taylor germ and any
positive exponent k. Its whole parameter disk is injective, including the center. -/
theorem normalize_monomial_germ {k : ℕ} (hk : 0 < k) {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) :
    ∃ b l : ℕ, 0 < b ∧ 0 < l ∧ k=b*l ∧ ∃ G : ℂ → ℂ,
      HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ (fun j => p.coeff (b*j))) 0 ∧
      (fun z : ℂ => ((z^b)^l,G (z^b))) =ᶠ[𝓝 0] (fun z => (z^k,f z)) ∧
      ∃ r : ℝ, 0 < r ∧ InjOn (fun s : ℂ => (s^l,G s)) (Metric.ball 0 r) := by
  classical
  let P (b : ℕ) := b ∣ k ∧ ∀ n : ℕ, p.coeff n ≠ 0 → b ∣ n
  let b := Nat.findGreatest P k
  have h1 : P 1 := ⟨one_dvd _, fun _ _ => one_dvd _⟩
  have hb : 0 < b := Nat.le_findGreatest hk h1
  have H : P b := Nat.findGreatest_spec hk h1
  obtain ⟨l,hl⟩ := H.1
  have hL : 0<l := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp_all
  obtain ⟨G,hG,hg⟩ := analytic_power_factor hb hp H.2
  refine ⟨b,l,hb,hL,hl,G,hG,?_,primitive_taylor_parametrization hL hG ?_⟩
  · filter_upwards [hg] with t ht
    simp only [← pow_mul, ← hl, ht]
  · intro m hm hm'
    have hkm : b*m ∣ k := hl ▸ Nat.mul_dvd_mul_left b hm
    have hmP : P (b*m) := ⟨hkm,by
      intro n hn
      obtain ⟨j,hj⟩ := H.2 n hn
      have h' : m ∣ j := hm' j (by simpa only [FormalMultilinearSeries.coeff_ofScalars, ← hj] using hn)
      exact hj ▸ Nat.mul_dvd_mul_left b h'⟩
    have hle : b*m ≤ b := Nat.le_findGreatest (Nat.le_of_dvd hk hkm) hmP
    have hM : m ≤ 1 := (Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_one] using hle) hb)
    have hm0 : m ≠ 0 := fun he => (by simpa [he] using hm : l=0) |> hL.ne'
    omega

#print axioms normalize_monomial_germ
end KiwiLean.R405
