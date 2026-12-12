import DiscFourierSeries
namespace KiwiLean.P3a
open scoped BigOperators

theorem discSeries_logarithmic_square_bound {L : ℂ→ℂ} {b : ℕ→ℂ} (hb : DiscSeries L b)
    (r₀ K D : ℝ) (hr₀ : r₀<1) (hK : 0≤K) (hD : 0≤D)
    (hRe : ∀ z, r₀≤‖z‖ → ‖z‖<1 → |(L z).re|≤K+D*Real.log ((1-‖z‖)⁻¹)) :
    ∃ B C : ℝ, 0≤B ∧ 0≤C ∧ ∀ N : ℕ,
      ∑ n∈Finset.Icc 1 N, ‖b n‖^2 ≤ 16*(B+C*Real.log ((N:ℝ)+1))^2 := by
  let δ := min (1-r₀) (1/2)
  have hδ : 0<δ := lt_min (sub_pos.mpr hr₀) (by norm_num)
  have hδh : δ≤1/2 := min_le_right _ _
  have hδr : δ≤1-r₀ := min_le_left _ _
  have hlogδ : 0≤Real.log δ⁻¹ := Real.log_nonneg (by apply (one_le_inv₀ hδ).mpr; linarith)
  refine ⟨K+D*Real.log δ⁻¹,D,by positivity,hD,?_⟩
  intro N
  let E : ℝ := (N:ℝ)+1
  let r := 1-δ/E
  have hE : 1≤E := by dsimp [E]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hE0 : 0<E := zero_lt_one.trans_le hE
  have hδE : δ/E≤δ := div_le_self hδ.le hE
  have hr : 0≤r := by dsimp [r]; linarith
  have hr1 : r<1 := by dsimp [r]; exact sub_lt_self _ (div_pos hδ hE0)
  have hrr : r₀≤r := by dsimp [r]; linarith
  have hGap : (1-r)⁻¹ = E*δ⁻¹ := by
    have H : 1-r=δ/E := by dsimp [r]; ring
    rw [H,inv_div,div_eq_mul_inv]
  let M := K+D*Real.log δ⁻¹+D*Real.log E
  have hM : 0≤M := by
    have HE := Real.log_nonneg hE
    dsimp [M]
    positivity
  have H := discSeries_square_bound hb r M hr hr1 hM (fun z hz => by
    have H := hRe z (hz.symm ▸ hrr) (hz.symm ▸ hr1)
    rw [hz,hGap,Real.log_mul hE0.ne' (inv_ne_zero hδ.ne')] at H
    dsimp [M]; linarith) (Finset.Icc 1 N)
    (fun n hn => (Finset.mem_Icc.mp hn).1)
  have hpow (n : ℕ) (hn : n≤N) : (1/2:ℝ)≤r^n := by
    have hBern := one_add_mul_le_pow (a:=-(δ/E)) (show (-2:ℝ) ≤ -(δ/E) by linarith) n
    have he : (n:ℝ)*(δ/E)≤δ := by
      rw [←mul_div_assoc,div_le_iff₀ hE0,mul_comm δ E]
      exact mul_le_mul_of_nonneg_right (by
        change (n:ℝ)≤(N:ℝ)+1
        have H : (n:ℝ)≤N := by exact_mod_cast hn
        linarith) hδ.le
    change 1 + (n:ℝ)*(-(δ/E))≤r^n at hBern
    linarith
  have hSum : (∑ n∈Finset.Icc 1 N, ‖b n‖^2)/4 ≤
      ∑ n∈Finset.Icc 1 N, ‖b n‖^2*r^(2*n) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro n hn
    have hp := hpow n (Finset.mem_Icc.mp hn).2
    have HH : (1/4:ℝ)≤r^(2*n) := by
      rw [Nat.mul_comm 2 n,pow_mul]
      nlinarith
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left HH (sq_nonneg ‖b n‖)
  dsimp only [M,E] at H
  linarith

#print axioms discSeries_logarithmic_square_bound
end KiwiLean.P3a
