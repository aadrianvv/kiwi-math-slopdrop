import KiwiLean.R398.PeelKernel

/-!
# One angular impulse from the boundary Herglotz integral

The measure is positive with total mass equal to the step's clock
loss. Its support is expressed in a fixed lift relative to the
initial block tip. Near the reflecting end the retained mark is
on the appropriate side of the replacement arc.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

def Impulse (u a b δ : ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.real univ = δ ∧
    (∀ᵐ t ∂μ, |t| ≤ 4*u ∧ (a ≤ 1/2 → t ≤ b)) ∧
    b-a = ∫ t, kernel (b-t) ∂μ

theorem Impulse.left {u a b δ : ℝ} (h : Impulse u a b δ) (small : u ≤ 1/100)
    (jump : |b-a| ≤ u) (near : a ≤ 1/2) : a ≤ b := by
  obtain ⟨μ,_,_,support,eq⟩ := h
  rw [← sub_nonneg,eq]
  apply integral_nonneg_of_ae
  filter_upwards [support] with t ht
  exact kernel_left ⟨sub_nonneg.mpr (ht.2 near),by
    linarith only [near,(abs_le.mp jump).2,(abs_le.mp ht.1).1,small,two_le_pi]⟩

theorem Impulse.far {u a b δ v d : ℝ} (h : Impulse u a b δ)
    (up : 0 < u) (wide : 32*u ≤ d) (dist : d ≤ distEnd v)
    (close : |a-v| ≤ u) (jump : |b-a| ≤ u) :
    |b-a| *d ≤ 8*δ ∧ |b-a-kernel v*δ| *d^2 ≤ 384*u*δ := by
  obtain ⟨μ,fin,mass,support,eq⟩ := h
  have dp : 0 < d := by linarith
  have estimates : ∀ᵐ t ∂μ,
      ‖kernel (b-t)‖ ≤ 8/d ∧ ‖kernel (b-t) - kernel v‖ ≤ 384*u/d^2 := by
    filter_upwards [support] with t ht
    have le : |b-t-v| ≤ 6*u := by
      obtain ⟨a₁,a₂⟩ := abs_le.mp close
      obtain ⟨b₁,b₂⟩ := abs_le.mp jump
      obtain ⟨t₁,t₂⟩ := abs_le.mp ht.1
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    obtain ⟨l,r⟩ := kernel_move dp dist (le.trans (by linarith only [wide,up]))
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    refine ⟨l,r.trans ?_⟩
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [le]) (sq_nonneg _)
  have bd := estimates.mono fun _ h => h.1
  have meas : Measurable (fun t => kernel (b-t)) := by
    simp_rw [kernel,cot_eq_cos_div_sin]
    fun_prop
  have int : Integrable (fun t => kernel (b-t)) μ :=
    Integrable.mono' (integrable_const (8/d)) meas.aestronglyMeasurable bd
  have h₁ := norm_integral_le_of_norm_le_const bd
  have h₂ := norm_integral_le_of_norm_le_const (estimates.mono fun _ h => h.2)
  rw [Real.norm_eq_abs,← eq,mass,div_mul_eq_mul_div] at h₁
  rw [integral_sub int (integrable_const _),integral_const,smul_eq_mul,← eq,mass,
    mul_comm δ,Real.norm_eq_abs,div_mul_eq_mul_div] at h₂
  exact ⟨(le_div_iff₀ dp).mp h₁,(le_div_iff₀ (by positivity)).mp h₂⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
