import KiwiLean.R398.CardyCubic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Recovering the complex slope from a physical circle.
This is the Cauchy differentiation step in CARDY §5, including
the two small-power terms in the rate. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex
open scoped Topology
noncomputable section

/-- Subtract the affine slope before applying Cauchy's estimate.
Only the values of the primitive approximation on the circle
are used. -/
theorem cauchy_slope_recovery {H G : ℂ → ℂ} {z slope : ℂ} {r localError corrError : ℝ}
    (rp : 0 < r) (hol : DiffContOnCl ℂ H (ball z r))
    (localFit : ∀ w ∈ sphere z r, ‖G w-G z-(w-z)*slope‖ ≤ r*localError)
    (corr : ∀ w ∈ sphere z r, ‖H w-G w‖ ≤ corrError) :
    ‖deriv H z-slope‖ ≤ localError + corrError/r := by
  let A : ℂ → ℂ := fun w => G z + (w-z)*slope
  have Ad : Differentiable ℂ A := by dsimp [A]; fun_prop
  have Ad' : HasDerivAt A slope z := by
    have d := (((hasDerivAt_id z).sub_const z).mul_const slope).const_add (G z)
    simpa [A,id] using d
  let P : ℂ → ℂ := fun w => H w-A w
  have Ph : DiffContOnCl ℂ P (ball z r) :=
    hol.sub (Ad.differentiableOn.diffContOnCl)
  have pd : HasDerivAt P (deriv H z-slope) z :=
    (hol.differentiableAt isOpen_ball (mem_ball_self rp)).hasDerivAt.sub Ad'
  have pb (w : ℂ) (hw : w ∈ sphere z r) : ‖P w‖ ≤ r*localError + corrError := by
    have eq : P w = (G w-G z-(w-z)*slope)+(H w-G w) := by dsimp [P,A]; ring
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add (localFit w hw) (corr w hw))
  have C := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rp Ph pb
  rw [pd.deriv] at C
  have eq : (r*localError+corrError)/r = localError+corrError/r := by
    field_simp
  exact eq ▸ C

/-- The arithmetic of the interior scales in (6). The conservative
exponent `ξ²/4` works uniformly for `0 < ξ ≤ 1` and `0 ≤ b ≤ ξ/20`. -/
theorem slope_scale_bound {m ξ b c L E : ℝ}
    (one : 1 ≤ m) (ξp : 0 < ξ) (ξs : ξ ≤ 1) (bs : b ≤ ξ/20)
    (cp : 0 < c) (Lp : 0 ≤ L) (Ep : 0 ≤ E) :
    let r := m^(1-ξ/2)
    let d := c*m^(1-2*b)
    L*(r/d)^ξ + (E*m^(1+2*b)*d^(-ξ))/r ≤ (L+E)*c^(-ξ)*m^(-(ξ^2/4)) := by
  let r := m^(1-ξ/2)
  let d := c*m^(1-2*b)
  change L*(r/d)^ξ + (E*m^(1+2*b)*d^(-ξ))/r ≤ (L+E)*c^(-ξ)*m^(-(ξ^2/4))
  have mp : 0 < m := zero_lt_one.trans_le one
  have slack₁ : (2*b-ξ/2)*ξ ≤ -(ξ^2/4) := by
    have t : 0 ≤ (ξ/20-b)*ξ := mul_nonneg (sub_nonneg.mpr bs) ξp.le
    nlinarith only [t, sq_nonneg ξ]
  have slack₂ : 2*b*(1+ξ)-ξ/2 ≤ -(ξ^2/4) := by
    have t : 0 ≤ (ξ/20-b)*(1+ξ) := mul_nonneg (sub_nonneg.mpr bs) (by linarith only [ξp])
    have u : 0 ≤ (1-ξ)*ξ := mul_nonneg (sub_nonneg.mpr ξs) ξp.le
    nlinarith only [t,u,ξp]
  have ratio : r/d = m^(2*b-ξ/2)/c := by
    change m^(1-ξ/2)/(c*m^(1-2*b)) = _
    rw [show (c*m^(1-2*b)) = (m^(1-2*b))*c from mul_comm _ _,
      ← div_div,← Real.rpow_sub mp]
    congr 2
    ring
  have F : L*(r/d)^ξ = L*c^(-ξ)*m^((2*b-ξ/2)*ξ) := by
    rw [ratio,Real.div_rpow (Real.rpow_nonneg mp.le _) cp.le,← Real.rpow_mul mp.le,Real.rpow_neg cp.le]
    ring
  have dPower : d^(-ξ) = c^(-ξ) * m^((1-2*b)*(-ξ)) := by
    change (c*m^(1-2*b))^(-ξ) = _
    rw [Real.mul_rpow cp.le (Real.rpow_nonneg mp.le _),Real.rpow_mul mp.le]
  have er : m^(1+2*b)/r = m^(2*b+ξ/2) := by
    change m^(1+2*b)/m^(1-ξ/2) = _
    rw [← Real.rpow_sub mp]
    congr 1
    ring
  have R : E*m^(1+2*b)*d^(-ξ)/r = E*c^(-ξ)*m^(2*b*(1+ξ)-ξ/2) := calc
    _ = E*c^(-ξ)*((m^(1+2*b)/r)*m^((1-2*b)*(-ξ))) := by rw [dPower];ring
    _ = _ := by
      rw [er,← Real.rpow_add mp]
      congr 2
      ring
  have c0 := Real.rpow_nonneg cp.le (-ξ)
  rw [F,R,add_mul,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one slack₁) (mul_nonneg Lp c0))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one slack₂) (mul_nonneg Ep c0))

/-- Literal (6) from the primitive-correction and circle-fit estimates.
These are the two geometric/observable estimates that the Cauchy step
needs, and are not asserted by this theorem. -/
theorem cauchy_slope_power {H G : ℂ → ℂ} {z slope : ℂ}
    {m ξ b c L E : ℝ} (one : 1 ≤ m) (ξp : 0 < ξ) (ξs : ξ ≤ 1) 
    (bs : b ≤ ξ/20) (cp : 0 < c) (Lp : 0 ≤ L) (Ep : 0 ≤ E) :
    let r := m^(1-ξ/2)
    let d := c*m^(1-2*b)
    DiffContOnCl ℂ H (ball z r) →
    (∀ w ∈ sphere z r, ‖G w-G z-(w-z)*slope‖ ≤ r*(L*(r/d)^ξ)) →
    (∀ w ∈ sphere z r, ‖H w-G w‖ ≤ E*m^(1+2*b)*d^(-ξ)) →
    ‖deriv H z-slope‖ ≤ (L+E)*c^(-ξ)*m^(-(ξ^2/4)) := by
  intro r d hol localFit corr
  have rp : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le one) _
  exact (cauchy_slope_recovery rp hol localFit corr).trans (slope_scale_bound one ξp ξs bs cp Lp Ep)

#print axioms cauchy_slope_recovery
#print axioms slope_scale_bound
#print axioms cauchy_slope_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

