import KiwiLean.R033.IIDAvoidVanish
import KiwiLean.R033.UniversalCenteredLower

/-! The centered iid no-root exponent is universal. It equals four times
the persistence rate of the stationary sech process. This statement does
not assume any numerical identification of that rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem centered_iid_exponent :
    ∃ (β : ℝ) (G : PathLaw stationary), β ∈ Icc (1/8:ℝ) (1/4) ∧ HasRate G.samples G.μ β ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ), iIndepFun X μ → (∀ i, Measurable (X i)) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], (∀ i, HasLaw (X i) ν μ) →
      (∫ x, x ∂ν) = 0 → (∫ x, x^2 ∂ν) = 1 →
      ∀ {γ : ℝ}, 3 < γ → Integrable (momentLoad (fun x : ℝ => x) γ) ν →
      ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
        μ.real {ω | Avoid (kac (n+1) (fun j => X j ω))} ∈
          Icc ((n:ℝ)^(-(4*β+ε))) ((n:ℝ)^(-(4*β-ε))) := by
  obtain ⟨β,G,br,rate,low⟩ := universal_centered_lower
  refine ⟨β,G,br,rate,?_⟩
  intro Ω _ μ _ X ind mx ν _ iid m0 m2 γ hg mom ε ep
  have b : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) br.1
  let δ := min β ε
  have dp : 0 < δ := lt_min b ep
  let q := 4*β-δ
  have qp : 0 ≤ q := by unfold q δ; linarith [min_le_left β ε]
  have high := iid_avoid_vanish X ind mx ν iid m0 m2 hg mom G rate dp
  have two : 0 < (2:ℝ)^q := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (high.eventually_le_const (inv_pos.mpr two))
  filter_upwards [low X ind mx ν iid m0 m2 hg mom ep,eventually_ge_atTop (2*N+1)] with n hn large
  intro even
  refine ⟨(hn even).2,?_⟩
  obtain ⟨k,hk⟩ := even
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let p := μ.real (avoidAt X (n+1))
  have small : degreeWeight q k * p ≤ ((2:ℝ)^q)⁻¹ := by
    have H := hN k (by omega)
    rw [show 2*k = n by omega] at H
    exact H
  have bound : (n:ℝ)^q ≤ (2:ℝ)^q * degreeWeight q k := by
    unfold degreeWeight
    rw [←Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (show n ≤ 2*(k+1) by omega)) qp
  have nq : 0 < (n:ℝ)^q := Real.rpow_pos_of_pos (zero_lt_one.trans_le np) q
  change p ≤ _
  refine le_trans (b:=(n:ℝ)^(-q)) ?_ ?_
  · rw [Real.rpow_neg (by positivity),←one_div,le_div_iff₀ nq,mul_comm]
    apply (mul_le_mul_of_nonneg_right bound (show 0 ≤ p from measureReal_nonneg)).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left small two.le).trans_eq (mul_inv_cancel₀ two.ne')
  · exact Real.rpow_le_rpow_of_exponent_le np (by unfold q δ; linarith [min_le_right β ε])

#print axioms centered_iid_exponent
end KiwiLean.R033
