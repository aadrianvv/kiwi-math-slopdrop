module

public import KiwiLean.S0256.MatrixNorm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace KiwiLean.S0256

open scoped BigOperators Topology

noncomputable section

def signValue (k : Fin 2) : ℝ := if k = 0 then 1 else -1

def signWeight (μ : ℝ) (k : Fin 2) : ℝ := (1 + signValue k * μ) / 2

@[simp] theorem signValue_zero : signValue 0 = 1 := by norm_num [signValue]

@[simp] theorem signValue_one : signValue 1 = -1 := by norm_num [signValue]

theorem sum_signWeight (μ : ℝ) : ∑ k, signWeight μ k = 1 := by
  rw [Fin.sum_univ_two]
  norm_num [signWeight]
  ring

theorem sum_signWeight_mul_signValue (μ : ℝ) :
    ∑ k, signWeight μ k * signValue k = μ := by
  rw [Fin.sum_univ_two]
  norm_num [signWeight]
  ring

theorem signWeight_nonneg {μ : ℝ} (hμ : |μ| ≤ 1) (k : Fin 2) :
    0 ≤ signWeight μ k := by
  rcases abs_le.mp hμ with ⟨hlo, hhi⟩
  fin_cases k <;> norm_num [signWeight] <;> linarith

theorem half_le_signWeight {t s : ℝ} (ht0 : 0 ≤ t)
    (hs : s = 1 ∨ s = -1) (k : Fin 2) :
    (1 - t) / 2 ≤ signWeight (t * s) k := by
  rcases hs with rfl | rfl <;> fin_cases k <;> norm_num [signWeight] <;> linarith

theorem sum_weighted_det_one_sub_diagonal_mul
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (v : κ → ℝ) (w : ι → κ → ℝ)
    (hw : ∀ i, ∑ k, w i k = 1) :
    ∑ q : ι → κ, (∏ i, w i (q i)) *
        (1 - Matrix.diagonal (fun i => v (q i)) * A).det =
      (1 - Matrix.diagonal (fun i => ∑ k, w i k * v k) * A).det := by
  classical
  simp only [Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  let ε : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let B : (ι → ℝ) → Matrix ι ι ℝ := fun d => 1 - Matrix.diagonal d * A
  calc
    _ = ε * ∑ q : ι → κ, (∏ i, w i (q i)) *
        ∏ i, B (fun i => v (q i)) (σ i) i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [ε, B]
      ring
    _ = ε * ∑ q : ι → κ, ∏ i,
        (w i (q i) * B (fun i => v (q i)) i (σ.symm i)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      calc
        _ = ∏ i, (w (σ i) (q (σ i)) * B (fun i => v (q i)) (σ i) i) := by
          rw [← Equiv.prod_comp σ (fun i => w i (q i)), ← Finset.prod_mul_distrib]
        _ = _ := by
          simpa using (Equiv.prod_comp σ (fun j =>
            w j (q j) * B (fun i => v (q i)) j (σ.symm j)))
    _ = ε * ∏ i, ∑ k, w i k *
        B (fun _ => v k) i (σ.symm i) := by
      congr 1
      exact (Fintype.prod_sum (fun i k =>
        w i k * B (fun _ => v k) i (σ.symm i))).symm
    _ = ε * ∏ i, B (fun i => ∑ k, w i k * v k) i (σ.symm i) := by
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp only [B, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_mul]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [← Finset.sum_mul, hw i, one_mul]
      · simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
    _ = _ := by
      simpa [ε, B] using (Equiv.prod_comp σ (fun j =>
        B (fun i => ∑ k, w i k * v k) j (σ.symm j))).symm

theorem sum_uniform_sign_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    ∑ q : ι → Fin 2, (∏ _i : ι, (1 / 2 : ℝ)) *
        (1 - Matrix.diagonal (fun i => signValue (q i)) * A).det = 1 := by
  classical
  have h := sum_weighted_det_one_sub_diagonal_mul A signValue
    (fun _ _ => (1 / 2 : ℝ)) (fun i => by rw [Fin.sum_univ_two]; norm_num)
  simpa [Fin.sum_univ_two] using h

theorem sum_biased_sign_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : ι → ℝ) (t : ℝ) :
    ∑ q : ι → Fin 2, (∏ i, signWeight (t * S i) (q i)) *
        (1 - Matrix.diagonal (fun i => signValue (q i)) * A).det =
      (1 - Matrix.diagonal (fun i => t * S i) * A).det := by
  classical
  simpa only [sum_signWeight_mul_signValue] using
    (sum_weighted_det_one_sub_diagonal_mul A signValue
      (fun i k => signWeight (t * S i) k) (fun i => sum_signWeight (t * S i)))

theorem one_sub_biased_diagonal_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : ι → ℝ) {s r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    1 - Matrix.diagonal (fun i => (s / r) * S i) * (s⁻¹ • A) =
      1 - Matrix.diagonal S * (r⁻¹ • A) := by
  ext i j
  by_cases h : i = j <;>
    simp [h, Matrix.diagonal_mul, Matrix.smul_apply] <;>
    field_simp [hs, hr]

theorem normalized_det_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : ι → ℝ) (hS : ∀ i, S i = 1 ∨ S i = -1)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hsr : s ≤ r)
    (hpos : ∀ q : ι → Fin 2,
      0 < (1 - Matrix.diagonal (fun i => signValue (q i)) * (s⁻¹ • A)).det) :
    (1 - s / r) ^ Fintype.card ι ≤
      (1 - Matrix.diagonal S * (r⁻¹ • A)).det := by
  classical
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hr0 : r ≠ 0 := ne_of_gt hr
  have ht0 : 0 ≤ s / r := div_nonneg hs.le hr.le
  have ht1 : s / r ≤ 1 := by
    rw [div_le_one hr]
    exact hsr
  have hlower : 0 ≤ (1 - s / r) / 2 :=
    div_nonneg (sub_nonneg.mpr ht1) (by norm_num)
  have hweight (q : ι → Fin 2) :
      ((1 - s / r) / 2) ^ Fintype.card ι ≤
        ∏ i, signWeight ((s / r) * S i) (q i) := by
    calc
      _ = ∏ _i : ι, ((1 - s / r) / 2) := by simp [div_pow]
      _ ≤ _ := Finset.prod_le_prod₀
        (fun _ _ => hlower)
        (fun i _ => half_le_signWeight ht0 (hS i) (q i))
  have huniform := sum_uniform_sign_det (s⁻¹ • A)
  have hbiased := sum_biased_sign_det (s⁻¹ • A) S (s / r)
  rw [one_sub_biased_diagonal_smul A S hs0 hr0] at hbiased
  have hterm (q : ι → Fin 2) :
      (1 - s / r) ^ Fintype.card ι *
          ((∏ _i : ι, (1 / 2 : ℝ)) *
            (1 - Matrix.diagonal (fun i => signValue (q i)) * (s⁻¹ • A)).det) ≤
        (∏ i, signWeight ((s / r) * S i) (q i)) *
          (1 - Matrix.diagonal (fun i => signValue (q i)) * (s⁻¹ • A)).det := by
    have hprod : (1 - s / r) ^ Fintype.card ι * (∏ _i : ι, (1 / 2 : ℝ)) ≤
        ∏ i, signWeight ((s / r) * S i) (q i) := by
      calc
        _ = ((1 - s / r) / 2) ^ Fintype.card ι := by
          simp only [Finset.prod_const, Finset.card_univ]
          rw [← mul_pow]
          congr 1
          ring
        _ ≤ _ := hweight q
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hprod (hpos q).le
  have hsum := Finset.sum_le_sum
    (s := (Finset.univ : Finset (ι → Fin 2))) (fun q _ => hterm q)
  rw [hbiased] at hsum
  have hleft :
      (∑ q : ι → Fin 2, (1 - s / r) ^ Fintype.card ι *
        ((∏ _i : ι, (1 / 2 : ℝ)) *
          (1 - Matrix.diagonal (fun i => signValue (q i)) * (s⁻¹ • A)).det)) =
      (1 - s / r) ^ Fintype.card ι := by
    rw [← Finset.mul_sum, huniform, mul_one]
  rw [hleft] at hsum
  exact hsum

theorem det_sub_diagonal_mul_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : ι → ℝ) (hS : ∀ i, S i = 1 ∨ S i = -1)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hsr : s ≤ r)
    (hpos : ∀ q : ι → Fin 2,
      0 < (1 - Matrix.diagonal (fun i => signValue (q i)) * (s⁻¹ • A)).det) :
    (r - s) ^ Fintype.card ι ≤
      (r • (1 : Matrix ι ι ℝ) - Matrix.diagonal S * A).det := by
  have h := normalized_det_lower_bound A S hS hs hr hsr hpos
  have hmul := mul_le_mul_of_nonneg_left h
    (pow_nonneg hr.le (Fintype.card ι))
  have hr0 : r ≠ 0 := ne_of_gt hr
  calc
    (r - s) ^ Fintype.card ι =
        r ^ Fintype.card ι * (1 - s / r) ^ Fintype.card ι := by
      rw [← mul_pow]
      congr 1
      field_simp [hr0]
    _ ≤ r ^ Fintype.card ι *
        (1 - Matrix.diagonal S * (r⁻¹ • A)).det := hmul
    _ = (r • (1 - Matrix.diagonal S * (r⁻¹ • A))).det := by
      rw [Matrix.det_smul]
    _ = _ := by
      congr 1
      simp [smul_sub, smul_smul, hr0]

theorem det_sub_diagonal_mul_lower_bound_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (S : ι → ℝ) (hS : ∀ i, S i = 1 ∨ S i = -1)
    {a r : ℝ} (ha : 0 ≤ a) (har : a < r)
    (hpos : ∀ s : ℝ, a < s → ∀ q : ι → Fin 2,
      0 < (1 - Matrix.diagonal (fun i => signValue (q i)) * (s⁻¹ • A)).det) :
    (r - a) ^ Fintype.card ι ≤
      (r • (1 : Matrix ι ι ℝ) - Matrix.diagonal S * A).det := by
  let u : ℕ → ℝ := fun k => a + (r - a) * (1 / ((k : ℝ) + 1))
  have hr : 0 < r := ha.trans_lt har
  have hsmall : Filter.Tendsto (fun k : ℕ => (r - a) * (1 / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 ((r - a) * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r - a)
  have hu : Filter.Tendsto u Filter.atTop (𝓝 a) := by
    simpa [u] using hsmall.const_add a
  have hlim : Filter.Tendsto (fun k => r - u k) Filter.atTop (𝓝 (r - a)) := by
    simpa using hu.const_sub r
  apply le_of_tendsto' (hlim.pow (Fintype.card ι))
  intro k
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfrac0 : 0 < 1 / ((k : ℝ) + 1) := one_div_pos.mpr hk
  have hfrac1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hk]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hau : a < u k := by
    dsimp [u]
    have : 0 < (r - a) * (1 / ((k : ℝ) + 1)) :=
      mul_pos (sub_pos.mpr har) hfrac0
    linarith
  have hur : u k ≤ r := by
    dsimp [u]
    have hmul : (r - a) * (1 / ((k : ℝ) + 1)) ≤ (r - a) * 1 :=
      mul_le_mul_of_nonneg_left hfrac1 (sub_nonneg.mpr har.le)
    linarith
  exact det_sub_diagonal_mul_lower_bound A S hS (ha.trans_lt hau) hr hur
    (hpos (u k) hau)

end

end KiwiLean.S0256
