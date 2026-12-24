import KiwiLean.S0005.CutBlocks

/-! S0005. Excursion at an intermediate scale. On both sides impose
half-plane survival before and after a short prescribed movement.
The right path first moves up, then briefly crosses to the left. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

structure Scale (ε r : ℝ) : Prop where
  pos : 0 < ε
  small : 10*ε ≤ r
  tiny : r ≤ 1/100

namespace Scale
variable {ε r : ℝ} (s : Scale ε r)
include s

theorem rpos : 0 < r := by linarith [s.pos,s.small]
theorem first : 0 < r^2 := sq_pos_of_pos s.rpos
theorem last : 4*r^2 < 1 := by nlinarith [s.tiny,s.rpos]
theorem tail : 9/10 ≤ Real.sqrt (1-4*r^2) := by
  nlinarith [s.tiny,s.rpos,Real.sqrt_nonneg (1-4*r^2), Real.sq_sqrt (sub_nonneg.mpr s.last.le)]
omit s in
theorem top : Real.sqrt (1-4*r^2) ≤ 1 := by
  simpa using Real.sqrt_le_sqrt (sub_le_self 1 (show 0 ≤ 4*r^2 by positivity))

end Scale

def strategy (ε r x y : ℝ) : Set Curve :=
  block 0 (r^2) (pass (ε/r)) ∩
    (block (r^2) (2*r^2) (tube 0 y (1/10)) ∩
    (block (2*r^2) (3*r^2) (tube (-x) 0 (1/10)) ∩
    (block (3*r^2) (4*r^2) (tube x 0 (1/10)) ∩
      block (4*r^2) 1 (pass (r/10)))))

abbrev left (ε r : ℝ) := strategy ε r 0 0
abbrev right (ε r : ℝ) := strategy ε r 5 10

theorem strategy_meas (ε r x y : ℝ) : MeasurableSet (strategy ε r x y) :=
  (piece_meas _ _ (pass_meas _)).inter
    ((piece_meas _ _ (tube_meas _ _ _)).inter
    ((piece_meas _ _ (tube_meas _ _ _)).inter
    ((piece_meas _ _ (tube_meas _ _ _)).inter
      (piece_meas _ _ (pass_meas _)))))

variable {ε r x y : ℝ}
variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def strategyRate (μ : Measure Ω) (W : ℝ → Ω → ℂ) (x y : ℝ) :=
  passRate μ W * (mass μ W (tube 0 y (1/10)) *
    (mass μ W (tube (-x) 0 (1/10)) * (mass μ W (tube x 0 (1/10)) * passRate μ W))) / 10

theorem strategyRate_pos (h : Brownian μ W) (x y : ℝ) : 0 < strategyRate μ W x y := by
  have K := passRate_pos h
  have H (x y : ℝ) := tube_pos h x y (show (0:ℝ) < 1/10 by norm_num)
  unfold strategyRate
  exact div_pos (mul_pos K (mul_pos (H _ _) (mul_pos (H _ _) (mul_pos (H _ _) K)))) (by norm_num)

theorem strategy_mass (h : Brownian μ W) (s : Scale ε r) (x y : ℝ) :
    strategyRate μ W x y * ε ≤ mass μ W (strategy ε r x y) := by
  have hA := run h le_rfl s.first (by linarith [s.first,s.last]) (pass_meas (ε/r))
  have hB := run h s.first.le (show r^2 < 2*r^2 by linarith [s.first])
    (by linarith [s.first,s.last]) (tube_meas 0 y (1/10))
  have hC := run h (show 0 ≤ 2*r^2 by positivity) (show 2*r^2 < 3*r^2 by linarith [s.first])
    (by linarith [s.first,s.last]) (tube_meas (-x) 0 (1/10))
  have hD := run h (show 0 ≤ 3*r^2 by positivity) (show 3*r^2 < 4*r^2 by linarith [s.first])
    s.last.le (tube_meas x 0 (1/10))
  have hE := run h (by positivity) s.last le_rfl (pass_meas (r/10))
  have p := passRate_pos h
  have p₁ := pass_mass h (div_nonneg s.pos.le s.rpos.le)
    ((div_le_one s.rpos).mpr (by linarith [s.pos,s.small]))
  have p₂ := pass_mass h (show 0 ≤ r/10 by linarith [s.rpos]) (by linarith [s.tiny])
  have k := (hA.seq h (hB.seq h (hC.seq h (hD.seq h hE)))).rate
  rw [strategy,k]
  have R (x y : ℝ) : 0 ≤ mass μ W (tube x y (1/10)) := measureReal_nonneg
  apply le_trans _ (mul_le_mul p₁ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left p₂ (R _ _)) (R _ _)) (R _ _))
      (mul_nonneg (R _ _) (mul_nonneg (R _ _) (mul_nonneg (R _ _)
        (mul_nonneg p.le (by linarith [s.rpos]))))) measureReal_nonneg)
  unfold strategyRate
  have hn := s.rpos.ne'
  apply le_of_eq
  field_simp

#print axioms strategy_mass
end KiwiLean.S0005.Cut
