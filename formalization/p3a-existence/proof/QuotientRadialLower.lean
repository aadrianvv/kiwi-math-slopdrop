import IndicatorRadialBound
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

theorem one_sub_pow_le_mul_gap {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    1-x^k ≤ k*(1-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.cast_succ]
    have H := mul_le_mul_of_nonneg_left ih hx
    have H' := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (k : ℝ)*(1-x) by positivity)
    linarith

/-- A zero-free reduced product with a polynomial upper bound also has
a polynomial lower bound, by evaluating the product at a root of z. -/
theorem quotient_radial_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (H : ℂ → ℂ) (R : ℂ[X]) (hR : R ≠ 0)
    (hprod : ∀ z, ‖z‖<1 → (1-z)*(∏ i,H (z^w i)) = R.eval z)
    (r₀ : ℝ) (hr₀ : r₀ < 1) (K : ℝ) (hK : 0 < K) (N : ℕ)
    (hup : ∀ z, r₀ ≤ ‖z‖ → ‖z‖<1 → ‖H z‖ ≤ K * ((1-‖z‖)⁻¹)^N) :
    ∃ (r c : ℝ) (M : ℕ), 0 ≤ r ∧ r<1 ∧ 0<c ∧
      ∀ z, r ≤ ‖z‖ → ‖z‖<1 → c*(1-‖z‖)^M ≤ ‖H z‖ := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  let k := w i₀
  have hk : 0 < k := hw i₀
  let B : ℕ := ∑ i,w i
  have hB (i : ι) : w i ≤ B := Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
  have hB0 : 0 < B := (hw i₀).trans_le (hB i₀)
  obtain ⟨r₁,hr₁0,hr₁,hRpoly⟩ := polynomial_radial_lower R
  let δ : ℝ := min (1-r₁) ((1-r₀)/(B:ℝ))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hr₁) (div_pos (sub_pos.mpr hr₀) (by exact_mod_cast hB0))
  let r := max 0 (1-δ)
  let d := (Finset.univ.erase i₀).card
  let M := R.natDegree + N*d
  let c : ℝ := (‖R.leadingCoeff‖ * ((k:ℝ)⁻¹)^R.natDegree) / (2*(K*(k:ℝ)^N)^d)
  have hc : 0 < c := by
    have he : 0 < ‖R.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hR)
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    dsimp [c]
    positivity
  refine ⟨r,c,M,le_max_left _ _,max_lt zero_lt_one (by linarith),hc,?_⟩
  intro z hzr hz
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq z hk
  let t := ‖y‖
  let g := 1-‖z‖
  have hg : 0 < g := sub_pos.mpr hz
  have hyt : t < 1 := by
    by_contra! hle
    have he := congrArg norm hy
    rw [norm_pow] at he
    linarith [one_le_pow₀ hle (n:=k)]
  have ht0 : 0 ≤ t := norm_nonneg _
  have htz : ‖z‖ ≤ t := by
    rw [←hy,norm_pow]
    simpa only [pow_one] using (pow_le_pow_of_le_one ht0 hyt.le (show 1 ≤ k by omega))
  have hgδ : g ≤ δ := by
    have hrz := (le_max_right 0 (1-δ)).trans hzr
    dsimp [g]
    linarith
  have hr1y : r₁ ≤ t := by
    have h := hgδ.trans (min_le_left (1-r₁) ((1-r₀)/(B:ℝ)))
    dsimp [g] at h
    linarith
  have hratio : g / (k:ℝ) ≤ 1-t := by
    apply (div_le_iff₀ (by exact_mod_cast hk : (0:ℝ)<k)).mpr
    have H := one_sub_pow_le_mul_gap ht0 hyt.le k
    dsimp [g]
    rw [←hy,norm_pow]
    simpa [t,mul_comm] using H
  have hat (i : ι) : ‖y^w i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ ht0 hyt (hw i).ne'
  have hrad (i : ι) : r₀ ≤ ‖y^w i‖ := by
    rw [norm_pow]
    have h0 := one_sub_pow_le_mul_gap ht0 hyt.le (w i)
    have hBg := (le_div_iff₀' (by exact_mod_cast hB0 : (0:ℝ)<B)).mp
      (hgδ.trans (min_le_right (1-r₁) ((1-r₀)/(B:ℝ))))
    have hle : (w i : ℝ) * (1-t) ≤ (B:ℝ)*g :=
      mul_le_mul (by exact_mod_cast hB i) (by dsimp [g]; linarith) (by linarith) (by positivity)
    linarith
  have hinv (i : ι) : (1-‖y^w i‖)⁻¹ ≤ (k:ℝ)*g⁻¹ := by
    have H : g/(k:ℝ) ≤ 1-‖y^w i‖ := by
      apply hratio.trans
      rw [norm_pow]
      have he := pow_le_pow_of_le_one ht0 hyt.le (show 1 ≤ w i from hw i)
      rw [pow_one] at he
      linarith
    have hP : 0 < g/(k:ℝ) := div_pos hg (by exact_mod_cast hk)
    simpa [div_eq_mul_inv,mul_inv,inv_inv,mul_comm] using inv_anti₀ hP H
  have hother (i : ι) : ‖H (y^w i)‖ ≤ K*(k:ℝ)^N * (g⁻¹)^N := by
    refine (hup _ (hrad i) (hat i)).trans ?_
    have he := pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr (hat i).le)) (hinv i) N
    simpa only [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_left he hK.le
  let D := Finset.univ.erase i₀
  have hD : (∏ i ∈ D, ‖H (y^w i)‖) ≤ (K*(k:ℝ)^N * (g⁻¹)^N)^d := by
    have E := Finset.prod_le_prod₀ (s:=D) (fun i _ => norm_nonneg (H (y^w i)))
      (fun i _ => hother i)
    simpa [D,d] using E
  have hb : ‖1-y‖ ≤ 2 := by
    have H := norm_sub_le (1:ℂ) y
    rw [norm_one] at H
    linarith
  have hM : ‖R.eval y‖ ≤ 2 * ‖H z‖ * (K*(k:ℝ)^N * (g⁻¹)^N)^d := by
    rw [←hprod y hyt,norm_mul,norm_prod,← Finset.mul_prod_erase Finset.univ
      (fun i => ‖H (y^w i)‖) (Finset.mem_univ i₀)]
    change ‖1-y‖ * (‖H (y^k)‖ * ∏ i ∈ D, ‖H (y^w i)‖) ≤ _
    rw [hy,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hD
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hlo : ‖R.leadingCoeff‖ * (g/(k:ℝ))^R.natDegree ≤ ‖R.eval y‖ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (norm_nonneg _)).trans
      (hRpoly y hr1y hyt)
  have he := hlo.trans hM
  have hpow : g^M = g^R.natDegree * (g^N)^d := by simp [M,pow_add,pow_mul]
  have res := mul_le_mul_of_nonneg_right he (pow_nonneg (pow_nonneg hg.le N) d)
  have hl : ‖R.leadingCoeff‖ * (g/(k:ℝ))^R.natDegree * (g^N)^d =
      ‖R.leadingCoeff‖ * ((k:ℝ)⁻¹)^R.natDegree * g^M := by
    rw [hpow,div_eq_mul_inv,mul_pow]
    ring
  have hh : 2 * ‖H z‖ * (K * (k:ℝ)^N * (g⁻¹)^N)^d * (g^N)^d =
      ‖H z‖ * (2*(K * (k:ℝ)^N)^d) := by
    have hcanc : (((g⁻¹)^N)^d)*((g^N)^d) = 1 := by
      rw [inv_pow,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hg.ne'))]
    rw [mul_pow]
    calc
      _ = (2 * ‖H z‖ * (K*(k:ℝ)^N)^d) * ((((g⁻¹)^N)^d)*((g^N)^d)) := by ring
      _ = _ := by rw [hcanc,mul_one]; ring
  rw [hl,hh] at res
  have hc₁ : 0 < 2*(K*(k:ℝ)^N)^d := by positivity
  change c * g^M ≤ ‖H z‖
  have hrdiv := (div_le_iff₀ hc₁).mpr res
  rw [show c * g^M = ‖R.leadingCoeff‖ * ((k:ℝ)⁻¹)^R.natDegree * g^M /
      (2*(K*(k:ℝ)^N)^d) by dsimp [c]; ring]
  exact hrdiv

#print axioms quotient_radial_lower
end KiwiLean.P3a
