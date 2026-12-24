import KiwiLean.S0005.CutSeparation

/-! S0005. A finite list of mutually exclusive excursion scales brings
the probability of a successful pair of paths above the inverse time
ratio. This strict inequality is the input to the second moment bound. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

structure Plan where
  B : ℕ
  big : 100 ≤ (B:ℝ)
  ε : ℝ
  pos : 0 < ε
  eq : 4*Real.sqrt B*ε = 1
  n : ℕ
  r : Fin n → ℝ
  scales : ∀ i, Scale ε (r i)
  sep : ∀ i j, i < j → 2*r j ≤ r i

namespace Plan
variable (P : Plan)

theorem large : 10 ≤ Real.sqrt P.B := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [P.big]

theorem r_sep {i j : Fin P.n} (h : i < j) : 3*P.r j^2 ≤ P.r i^2 := by
  nlinarith [(P.scales j).first,(P.scales j).rpos,P.sep i j h]

theorem exclusive {i j : Fin P.n} (h : i ≠ j) {p : ℝ → ℂ} (hp : Continuous p) (hz : p 0 = 0)
    (hi : p ∈ right P.ε (P.r i)) (hj : p ∈ right P.ε (P.r j)) : False := by
  have H := right_shape (P.scales i) hp hz hi
  have K := right_shape (P.scales j) hp hz hj
  rcases lt_or_gt_of_ne h with h | h
  · exact K.dip.not_ge (H.early _ ⟨by positivity,P.r_sep h⟩)
  · exact H.dip.not_ge (K.early _ ⟨by positivity,P.r_sep h⟩)

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def q (μ : Measure Ω) (W : ℝ → Ω → ℂ) :=
  ∑ i : Fin P.n, mass μ W (left P.ε (P.r i)) * mass μ W (right P.ε (P.r i))

theorem lower (h : Brownian μ W) :
    P.n * (strategyRate μ W 0 0 * strategyRate μ W 5 10 * P.ε^2) ≤ P.q μ W := by
  let c := strategyRate μ W 0 0 * strategyRate μ W 5 10 * P.ε^2
  rw [show (P.n:ℝ)*c = ∑ _ : Fin P.n, c by simp]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have H := strategy_mass h (P.scales i) 0 0
  have K := strategy_mass h (P.scales i) 5 10
  have H' := mul_le_mul H K (mul_nonneg (strategyRate_pos h _ _).le P.pos.le)
    (show 0 ≤ mass μ W (strategy P.ε (P.r i) 0 0) from measureReal_nonneg)
  exact (show c = _ from by unfold c; ring).le.trans H'

private theorem make (n : ℕ) : ∃ P : Plan, P.n = n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1000 * (2:ℝ)^n)
  have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hk' : (10:ℝ) ≤ k := by linarith
  have hk0 : (0:ℝ) < k := by linarith
  let B := k^2
  let e := 1/(4*(k:ℝ))
  let r (i : Fin n) := 1/(100 * (2:ℝ)^i.val)
  have big : 100 ≤ (B:ℝ) := by unfold B; push_cast; nlinarith
  have eq : 4*Real.sqrt B*e = 1 := by
    unfold B e
    push_cast
    rw [Real.sqrt_sq hk0.le]
    field_simp
  have scales (i : Fin n) : Scale e (r i) := by
    have H := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) i.isLt.le
    have I : 1 ≤ (2:ℝ)^i.val := one_le_pow₀ (by norm_num)
    unfold e r
    constructor
    · positivity
    · field_simp; linarith
    · gcongr; linarith
  have sep (i j : Fin n) (h : i < j) : 2*r j ≤ r i := by
    have H := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
      (show i.val+1 ≤ j.val from h)
    rw [pow_succ] at H
    unfold r
    field_simp
    linarith
  exact ⟨⟨B,big,e,by unfold e; positivity,eq,n,r,scales,sep⟩,rfl⟩

theorem exists_good (h : Brownian μ W) : ∃ P : Plan, 1 < P.q μ W * P.B := by
  let C := strategyRate μ W 0 0 * strategyRate μ W 5 10
  have C0 : 0 < C := mul_pos (strategyRate_pos h _ _) (strategyRate_pos h _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (16/C)
  obtain ⟨P,hP⟩ := make n
  have H : 16 < P.n * C := by rw [hP]; exact (div_lt_iff₀ C0).mp hn
  refine ⟨P,lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (P.lower h) (Nat.cast_nonneg _))⟩
  have E := congrArg (· ^ 2) P.eq
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),one_pow] at E
  change 1 < P.n * (C * P.ε^2) * P.B
  calc
    _ = 16 * ((P.B:ℝ) * P.ε^2) := by linarith
    _ < (P.n * C) * ((P.B:ℝ) * P.ε^2) :=
      mul_lt_mul_of_pos_right H (by have := P.pos; have := P.big; positivity)
    _ = _ := by ring

end Plan
#print axioms Plan.exists_good
end KiwiLean.S0005.Cut
