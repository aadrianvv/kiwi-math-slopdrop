import KiwiLean.S0005.CutCompact

/-! S0005. Spatial scales and the accumulated displacement from
all smaller scales, by telescoping down to the candidate time. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

open Filter Topology
namespace Plan
variable (P : Plan)

def rad (n : ℕ) := Real.sqrt (P.R n)
def width (n : ℕ) := Real.sqrt (P.R n - P.R (n+1))

theorem rad_pos (n : ℕ) : 0 < P.rad n := Real.sqrt_pos.mpr (P.R_pos n)
theorem width_pos (n : ℕ) : 0 < P.width n := Real.sqrt_pos.mpr (sub_pos.mpr (P.R_lt n))
theorem rad_sq (n : ℕ) : P.rad n ^ 2 = P.R n := Real.sq_sqrt (P.R_pos n).le

theorem rad_zero : 1/3 < P.rad 0 ∧ P.rad 0 ≤ 1 := by
  constructor <;> nlinarith [P.rad_sq 0,P.rad_pos 0,P.R_zero]

theorem rad_anti : Antitone P.rad := fun _ _ h => Real.sqrt_le_sqrt (P.R_anti.antitone h)
theorem width_le (n : ℕ) : P.width n ≤ P.rad n :=
  Real.sqrt_le_sqrt (sub_le_self _ (P.R_pos _).le)

theorem rad_shrink (n : ℕ) : 10 * P.rad (n+1) ≤ P.rad n := by
  nlinarith [P.rad_sq n,P.rad_sq (n+1),P.R_small n,P.rad_pos n,P.rad_pos (n+1)]

theorem width_ge (n : ℕ) : P.rad n ≤ 2 * P.width n := by
  have E : P.width n ^ 2 = P.R n - P.R (n+1) :=
    Real.sq_sqrt (sub_nonneg.mpr (P.R_lt n).le)
  nlinarith [E,P.rad_sq n,P.R_small n,P.rad_pos n,P.width_pos n,P.R_pos (n+1)]

theorem rad_step (n : ℕ) : P.rad (n+1) = 4*P.ε*P.rad n := by
  have e : Real.sqrt P.B * P.rad (n+1) = P.rad n := by
    unfold rad
    rw [← Real.sqrt_mul (Nat.cast_nonneg _),P.R_succ]
  conv_rhs => rw [←e]
  linear_combination -(P.rad (n+1)) * P.eq

theorem eps_width (n : ℕ) : 4 * (P.width n * P.ε) ≤ P.rad (n+1) := by
  rw [P.rad_step]
  nlinarith [mul_le_mul_of_nonneg_right (P.width_le n) P.pos.le]

theorem dip_scale (n : ℕ) (i : Fin P.n) : P.rad (n+1) ≤ P.width n * P.r i := by
  rw [P.rad_step]
  nlinarith [mul_le_mul_of_nonneg_left (P.width_ge n) P.pos.le,
    mul_le_mul_of_nonneg_left (P.scales i).small (P.width_pos n).le,
    mul_pos P.pos (P.width_pos n)]

theorem dip_small (n : ℕ) (i : Fin P.n) : 100 * (P.width n * P.r i) ≤ P.rad n := by
  nlinarith [mul_le_mul_of_nonneg_left (P.scales i).tiny (P.width_pos n).le,P.width_le n]

theorem R_limit : Tendsto P.R atTop (𝓝 0) := by
  have e : Tendsto (fun n : ℕ => 8 * (P.B:ℝ)^n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (P.B:ℝ) by linarith [P.big])).const_mul_atTop
      (by norm_num)
  unfold R
  simp_rw [one_div]
  exact e.inv_tendsto_atTop

theorem rad_limit : Tendsto P.rad atTop (𝓝 0) := by
  unfold rad
  simpa only [Real.sqrt_zero] using P.R_limit.sqrt

theorem partition {s : ℝ} (hs : s ∈ Ioc 0 (P.R 0)) :
    ∃ n : ℕ, s ∈ Icc (P.R (n+1)) (P.R n) := by
  have H := (P.R_limit.eventually (gt_mem_nhds hs.1)).exists
  change ∃ n, P.R n < s at H
  have h := Nat.find_spec H
  generalize e : Nat.find H = m at h
  cases m with
  | zero => exact False.elim (hs.2.not_gt h)
  | succ n =>
    exact ⟨n,h.le,le_of_not_gt (Nat.find_min H (show n < Nat.find H by omega))⟩

theorem accumulated {f : ℝ → ℂ} (hf : Continuous f) (h0 : f 0 = 0)
    (step : ∀ i, 2 * P.width i ≤ (f (P.R i)).re - (f (P.R (i+1))).re ∧
      |(f (P.R i)).im - (f (P.R (i+1))).im| ≤ 2 * P.width i) (n : ℕ) :
    P.rad n ≤ (f (P.R n)).re ∧ |(f (P.R n)).im| ≤ 3 * P.rad n := by
  have c := (hf.tendsto 0).comp P.R_limit
  rw [h0] at c
  have re : Tendsto (fun i => (f (P.R i)).re - P.rad i) atTop (𝓝 0) := by
    simpa using (Complex.continuous_re.continuousAt.tendsto.comp c).sub P.rad_limit
  have im : Tendsto (fun i => |(f (P.R i)).im| - 3 * P.rad i) atTop (𝓝 0) := by
    simpa using (Complex.continuous_im.continuousAt.tendsto.comp c).abs.sub
      (P.rad_limit.const_mul 3)
  have m : Antitone (fun i => (f (P.R i)).re - P.rad i) := by
    apply antitone_nat_of_succ_le
    intro i
    linarith [(step i).1,P.width_ge i,P.rad_pos (i+1)]
  have l : Monotone (fun i => |(f (P.R i)).im| - 3 * P.rad i) := by
    apply monotone_nat_of_le_succ
    intro i
    linarith [(step i).2,P.width_le i,P.rad_shrink i,P.rad_pos i,
      abs_sub_abs_le_abs_sub (f (P.R i)).im (f (P.R (i+1))).im]
  exact ⟨sub_nonneg.mp (m.le_of_tendsto re n),sub_nonpos.mp (l.ge_of_tendsto im n)⟩

end Plan
#print axioms Plan.accumulated
end KiwiLean.S0005.Cut
