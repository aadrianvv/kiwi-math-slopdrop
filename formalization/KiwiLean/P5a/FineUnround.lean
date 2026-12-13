module

public import KiwiLean.P5a.FineUnit
public import KiwiLean.P5a.FineRounded

/-! # Removing the last rounding and closing the deterministic comparison

The weight changes by at most 1/K on a rounding cell. The absolute
comparison costs O(K²), so the additional cost is O(K), uniformly
in the level history. -/

@[expose] public section
namespace KiwiLean.P5a
open Real Finset ClockGrid SparseReplay
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {ρ V C B H : ℝ} {D T F : ClockTree} {s m d : ℕ}

private theorem third_mul (hρ : 0 < ρ) :
    ρ^(1/3:ℝ) * ρ^(2/3:ℝ) = ρ := by
  rw [← rpow_add hρ,show (1:ℝ)/3+2/3 = 1 by norm_num,rpow_one]

private theorem weight_rounding {x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) :
    |clockWeight ρ x - clockWeight ρ (rounded ρ x)| ≤ 1/ρ^(1/3:ℝ) := by
  let y := rounded ρ x
  have hi : 0 ≤ ⌊x / ρ^(2/3:ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hx (by positivity))
  have hy : 0 ≤ y := mul_nonneg (by exact_mod_cast hi) (by positivity)
  have he : clockWeight ρ x - clockWeight ρ y = ρ*(y-x)/((ρ+x)*(ρ+y)) := by
    unfold clockWeight
    field_simp
    ring
  change |clockWeight ρ x - clockWeight ρ y| ≤ _
  rw [he,abs_div,abs_mul,abs_of_pos hρ,abs_sub_comm,
    abs_of_pos (by positivity : 0 < (ρ+x)*(ρ+y))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : |x-y| ≤ ρ^(2/3:ℝ) := rounded_error hρ x
  calc
    _ ≤ ρ*ρ^(2/3:ℝ)*ρ^(1/3:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hρ.le) (by positivity)
    _ = ρ*ρ := by rw [mul_assoc,mul_comm (ρ^(2/3:ℝ)),third_mul hρ]
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul (le_add_of_nonneg_right hx) (le_add_of_nonneg_right hy)
        hρ.le (by positivity)

theorem ClockGrid.RoundedCost.unround (h : RoundedCost D T ρ B m)
    (hρ : 0 < ρ) (hD : ∀ j p, 0 ≤ D j p) (hmean : ∀ j, (𝔼 p, D j p) ≤ ρ)
    (hH : 0 ≤ H) (ht : (𝔼 p, |T m p|) ≤ 2*(H*ρ^(2/3:ℝ))) :
    (𝔼 p, clockWeight ρ (D m p) * T m p) ≤
      (B+2*H) * ρ^(1/3:ℝ) * √(codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m) := by
  let K := ρ^(1/3:ℝ)
  let A := codingFactor K (levelLoss ρ D) m
  let b := fun p => clockWeight ρ (rounded ρ (D m p))
  have hK : 0 < K := by unfold K; positivity
  have hA : 1 ≤ √A := Real.one_le_sqrt.mpr (DensityCode.factor_ge_one hρ hD hmean m)
  have h₁ : (𝔼 p, b p * T m p) ≤ B*K*√A := (le_abs_self _).trans h
  have h₂ : (𝔼 p, clockWeight ρ (D m p) * T m p) - (𝔼 p, b p * T m p) ≤
      (1/K)*(𝔼 p, |T m p|) := by
    rw [← expect_sub_distrib,mul_expect]
    refine expect_le_expect fun p _ => ?_
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (weight_rounding hρ (hD _ _)) (abs_nonneg _)
  have h₃ : (1/K)*(2*(H*ρ^(2/3:ℝ))) = 2*H*K := by
    have hh : ρ^(2/3:ℝ) = K*K := by
      unfold K
      rw [← rpow_add hρ,show (1:ℝ)/3+1/3 = 2/3 by norm_num]
    rw [hh]
    field_simp
  have h₄ := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1/K)).trans_eq h₃
  have h₅ := le_mul_of_one_le_right (by positivity : 0 ≤ 2*H*K) hA
  change _ ≤ (B+2*H)*K*√A
  linarith only [h₁,h₂,h₄,h₅]

theorem UnitControls.estimates (h : UnitControls D F T ρ V C s d)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hD : ∀ j p, 0 ≤ D j p)
    (hmean : ∀ j, (𝔼 p, D j p) ≤ ρ) (hs : s ≤ d)
    (hlarge : 32 * absBound V C ≤ ρ^(1/3:ℝ))
    (hr : ∀ m ∈ Ico s d, RoundedCost D T ρ B m)
    (hb : B+2*absBound V C ≤ H) (hw : changeBound V C ≤ H) :
    PolicyEstimates D F T ρ H s d := by
  have ha : absBound V C * ρ^(2/3:ℝ) ≤ ρ/32 := by
    have hh := mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ ρ^(2/3:ℝ))
    rw [third_mul hρ] at hh
    linarith
  refine ⟨(h.endpoint _ (mem_Icc.mpr ⟨le_rfl,hs⟩)).trans ha,
    (h.endpoint _ (mem_Icc.mpr ⟨hs,le_rfl⟩)).trans ha,?_,?_⟩
  · intro j hj
    exact ((hr j hj).unround hρ hD hmean (absBound_pos V hC).le (h.comparison j hj)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (sqrt_nonneg _))
  intro j hj
  exact (h.weights j hj).trans (add_le_add_right (mul_le_mul_of_nonneg_right hw (by positivity)) _)

end KiwiLean.P5a
