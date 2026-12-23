import KiwiLean.S0002.PhysicalCoefficients
import KiwiLean.S0002.VelocityLocalization

/-! Regularity is established for the actual radial, tangential and normal
displacement coordinates of an arbitrary competitive loop. In particular
the normal profile used by the unconditional certificate is truly AC and
has square-integrable derivative. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real MeasureTheory Set Spectral Pullback
open scoped InnerProductSpace Interval

theorem Triple.coord_derivatives (T : Triple) (u : ℝ→E) (v : E) (t : ℝ) (hu : HasDerivAt u v t) :
    deriv (T.aCoord u) t=T.bCoord u t+⟪v-T.eVel t,T.ePos t⟫_ℝ ∧
    deriv (T.bCoord u) t= -T.aCoord u t+⟪v-T.eVel t,T.eVel t⟫_ℝ ∧
    deriv (T.cCoord u) t=⟪v-T.eVel t,T.n⟫_ℝ := by
  have Ep := deriv_point T.e T.g t
  have G := deriv_velocity T.e T.g t
  have h := hu.sub Ep
  refine ⟨(h.inner ℝ Ep).deriv,?_,?_⟩
  · have eq : deriv (T.bCoord u) t=⟪u t-T.ePos t,-T.ePos t⟫_ℝ+⟪v-T.eVel t,T.eVel t⟫_ℝ := (h.inner ℝ G).deriv
    rw [eq,inner_neg_right];rfl
  · have eq : deriv (T.cCoord u) t=⟪u t-T.ePos t,(0:E)⟫_ℝ+⟪v-T.eVel t,T.n⟫_ℝ :=
      (h.inner ℝ (hasDerivAt_const t T.n)).deriv
    rw [eq,inner_zero_right,zero_add]

theorem Triple.coords_ac (T : Triple) (c : RoundSpeedLoop E) :
    AbsolutelyContinuousOnInterval (T.aCoord c.curve) 0 period ∧
    AbsolutelyContinuousOnInterval (T.bCoord c.curve) 0 period ∧
    AbsolutelyContinuousOnInterval (T.cCoord c.curve) 0 period := by
  let w (t : ℝ) := c.curve t-T.ePos t
  have pc : ContDiff ℝ 1 T.ePos := by unfold Triple.ePos orbitPoint;fun_prop
  have wa : AbsolutelyContinuousOnInterval w 0 period := c.ac.sub pc.contDiffOn.absolutelyContinuousOnInterval
  have fix' (n : E) : AbsolutelyContinuousOnInterval (fun t ↦ ⟪w t,n⟫_ℝ) 0 period := by
    have H := (innerSL ℝ n).lipschitzWith.comp_absolutelyContinuousOnInterval wa
    have ac0 : AbsolutelyContinuousOnInterval (fun t ↦ ⟪n,w t⟫_ℝ) 0 period := H
    convert ac0 using 1
    funext t;exact real_inner_comm _ _
  have s : AbsolutelyContinuousOnInterval sin 0 period := (show ContDiff ℝ 1 Real.sin by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have k : AbsolutelyContinuousOnInterval cos 0 period := (show ContDiff ℝ 1 Real.cos by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  constructor
  · convert (k.mul (fix' T.e)).add (s.mul (fix' T.g)) using 1
    funext t;change ⟪w t,cos t • T.e+sin t • T.g⟫_ℝ=_
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right];rfl
  constructor
  · convert (s.neg.mul (fix' T.e)).add (k.mul (fix' T.g)) using 1
    funext t;change ⟪w t,(-sin t) • T.e+cos t • T.g⟫_ℝ=_
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right];rfl
  · exact fix' T.n

theorem Triple.coords_period (T : Triple) (c : RoundSpeedLoop E) :
    T.aCoord c.curve period=T.aCoord c.curve 0 ∧ T.bCoord c.curve period=T.bCoord c.curve 0 ∧
      T.cCoord c.curve period=T.cCoord c.curve 0 := by
  have h : c.curve period=c.curve 0 := by simpa [period] using c.anti.periodic_two_mul 0
  simp [Triple.aCoord,Triple.bCoord,Triple.cCoord,h,Triple.ePos,Triple.eVel,orbitPoint,orbitVelocity,period]

theorem Triple.coords_deriv_L2 (T : Triple) (c : RoundSpeedLoop E) :
    MemLp (deriv (T.aCoord c.curve)) 2 dμ ∧ MemLp (deriv (T.bCoord c.curve)) 2 dμ ∧
    MemLp (deriv (T.cCoord c.curve)) 2 dμ := by
  have bounds : ∀ᵐ t ∂dμ, |deriv (T.aCoord c.curve) t|≤c.speed+3 ∧
      |deriv (T.bCoord c.curve) t|≤c.speed+3 ∧ |deriv (T.cCoord c.curve) t|≤c.speed+3 := by
    filter_upwards [c.speed_ae] with t ht
    have nz : deriv c.curve t≠0 := by intro h;rw [h,norm_zero] at ht;exact c.pos.ne ht
    obtain ⟨A,B,C⟩ := T.coord_derivatives _ _ t (differentiableAt_of_deriv_ne_zero nz).hasDerivAt
    obtain ⟨ep,gp⟩ := orbit_unit _ _ T.e_unit T.g_unit T.eg t
    change ‖T.ePos t‖=1 at ep
    change ‖T.eVel t‖=1 at gp
    have w : ‖c.curve t-T.ePos t‖≤2 := by simpa only [c.unit,ep,one_add_one_eq_two] using norm_sub_le (c.curve t) (T.ePos t)
    have v : ‖deriv c.curve t-T.eVel t‖≤c.speed+1 := by simpa only [ht,gp] using norm_sub_le (deriv c.curve t) (T.eVel t)
    have W (u : E) (h : ‖u‖=1) : |⟪c.curve t-T.ePos t,u⟫_ℝ|≤2 := (abs_real_inner_le_norm ..).trans (by simpa only [h,mul_one] using w)
    have V (u : E) (h : ‖u‖=1) : |⟪deriv c.curve t-T.eVel t,u⟫_ℝ|≤c.speed+1 :=
      (abs_real_inner_le_norm ..).trans (by simpa only [h,mul_one] using v)
    have wa : |T.aCoord c.curve t|≤2 := W (T.ePos t) ep
    have wb : |T.bCoord c.curve t|≤2 := W (T.eVel t) gp
    rw [A,B,C]
    refine ⟨(abs_add_le ..).trans (by linarith only [wb,V (T.ePos t) ep]),?_,by linarith only [V _ T.n_unit]⟩
    exact (abs_add_le ..).trans (by rw [abs_neg];linarith only [wa,V (T.eVel t) gp])
  refine ⟨MemLp.of_bound (stronglyMeasurable_deriv _).aestronglyMeasurable (c.speed+3) (bounds.mono fun _ h ↦ h.1),
    MemLp.of_bound (stronglyMeasurable_deriv _).aestronglyMeasurable (c.speed+3) (bounds.mono fun _ h ↦ h.2.1),
    MemLp.of_bound (stronglyMeasurable_deriv _).aestronglyMeasurable (c.speed+3) (bounds.mono fun _ h ↦ h.2.2)⟩

#print axioms Triple.coords_ac
#print axioms Triple.coords_deriv_L2
end
end KiwiLean.S0002.PhysicalFourier
