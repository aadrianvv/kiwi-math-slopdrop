module

public import KiwiLean.P5a.UnitRadius

/-! # The unweighted absolute costs

A single sign per node suffices. Applying this twice, once against
the node and once against the parent, controls the absolute comparison
as well as the absolute endpoint corrections. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real MeasureTheory Finset ClockGrid
open scoped BigOperators

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {m d n i : ℕ} {r : ℤ} {ρ V C c : ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ}

noncomputable def absBound (V C : ℝ) :=
  56 * (√(V * unitConstant C) + 16 * unitConstant C)

theorem absBound_pos (V : ℝ) (hC : 0 ≤ C) : 0 < absBound V C := by
  have hh := unitConstant_pos hC
  unfold absBound
  positivity

private theorem abs_arith {D : ℝ} (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hρ : 1 ≤ ρ) (hl : 1 ≤ log (2*ρ))
    (hbase : √ρ * log (2*ρ)^4 ≤ ρ^(2/3:ℝ)) (hD : D ≤ ρ) :
    56 * (√(V * D * (unitConstant C * log (2*ρ))) + 16*(unitConstant C * log (2*ρ))) ≤
      absBound V C * ρ^(2/3:ℝ) := by
  have hu := unitConstant_pos hC
  have hr := zero_lt_one.trans_le hρ
  have hs := Real.one_le_sqrt.mpr hρ
  have ht := le_self_pow₀ hl (by decide : (4:ℕ) ≠ 0)
  have he : √(log (2*ρ)) ≤ log (2*ρ) := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have h₁ := (mul_le_mul_of_nonneg_left (he.trans ht) (sqrt_nonneg ρ)).trans hbase
  have h₂ := (ht.trans (le_mul_of_one_le_left (by positivity) hs)).trans hbase
  have h₃ : √(V*D*(unitConstant C*log (2*ρ))) ≤ √(V*unitConstant C) * ρ^(2/3:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg _))
    rw [← sqrt_mul hr.le,← sqrt_mul (by positivity : 0 ≤ V*unitConstant C)]
    apply sqrt_le_sqrt
    have hh := mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ V*unitConstant C*log (2*ρ))
    linarith only [hh]
  unfold absBound
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ hu.le]

theorem UnitEstimate.absolute {D F : ClockNode m → ℝ}
    (h : UnitEstimate ρ V C D F) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hρ : ρ = (2:ℝ)^i) (hl : 1 ≤ log (2*ρ))
    (hbase : √ρ * log (2*ρ)^4 ≤ ρ^(2/3:ℝ)) (hD : (𝔼 p, D p) ≤ ρ) :
    (𝔼 p, |F p|) ≤ absBound V C * ρ^(2/3:ℝ) := by
  let a := fun p => if 0 ≤ F p then (2:ℤ)^i else -(2:ℤ)^i
  have hx : (((2:ℤ)^i:ℤ):ℝ) = ρ := by rw [hρ]; norm_cast
  have hr : 1 ≤ ρ := by rw [hρ]; exact one_le_pow₀ (by norm_num)
  have hn := (zero_lt_one.trans_le hr).ne'
  have ha (p) : |coeff ρ a p| ≤ 2 ∧ coeff ρ a p * F p = |F p| ∧ (coeff ρ a p)^2 = 1 := by
    by_cases hp : 0 ≤ F p
    · rw [coeff,show a p = (2:ℤ)^i from ite_eq_left hp,hx,div_self hn,abs_of_nonneg hp]
      norm_num
    · rw [coeff,show a p = -(2:ℤ)^i from ite_eq_right hp,Int.cast_neg,hx,neg_div,div_self hn,
        abs_of_neg (not_le.mp hp)]
      norm_num
  have hh := h a (fun p => (ha p).1)
  simp only [fun p => (ha p).2.1,fun p => (ha p).2.2,one_mul] at hh
  exact ((le_abs_self _).trans hh).trans (abs_arith hV hC hr hl hbase hD)

noncomputable def correctionTree (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) :=
  canonicalCorrection μ Y S z n r d c (canonicalNoise μ Y S z n r d c)

theorem comparison_child (hm : m < d) (p : ClockNode m) :
    comparisonTree μ Y S z n r d c m p =
      childAverage (cutValue μ Y S z n r d c clockParent) p - correctionTree μ Y S z n r d c m p := by
  have hw : 0 < (width d (m+1) : ℝ) := Nat.cast_pos.mpr (width_pos _ _)
  simp only [comparisonTree,canonicalComparison,cutComparison,childAverage,cutValue,
    clockParent_child,correctionTree,canonicalCorrection,correction,width_split hm,
    Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem comparison_absolute (hm : m < d)
    (h₁ : (𝔼 p, |correctionTree μ Y S z n r d c m p|) ≤ C)
    (h₂ : (𝔼 p : ClockNode (m+1), |cutValue μ Y S z n r d c clockParent p|) ≤ C) :
    (𝔼 p, |comparisonTree μ Y S z n r d c m p|) ≤ 2*C := by
  rw [mean_children] at h₂
  refine le_trans ?_ ((add_le_add h₂ h₁).trans_eq (by ring))
  rw [← expect_add_distrib]
  refine expect_le_expect fun p _ => ?_
  rw [comparison_child hm]
  apply le_trans (abs_sub _ _)
  apply add_le_add_left
  rw [childAverage,childAverage,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

end KiwiLean.P5a.SparseReplay
