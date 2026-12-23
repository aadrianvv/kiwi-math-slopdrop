import KiwiLean.S0002.UnrestrictedVariation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! In the co-moving round frame the entire spurious tangential/radial
kinetic contribution is nonnegative up to 4∫a², not a C¹ or supremum error.
For a sphere curve a=-‖u−e‖²/2, so the loss is quartic in the displacement. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory
open scoped Interval InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual radial coordinate of a sphere displacement. -/
theorem sphere_radial_coordinate {e u : E} (he : ‖e‖=1) (hu : ‖u‖=1) :
    ⟪u-e,e⟫_ℝ= -(‖u-e‖^2)/2 := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,he,hu];ring

/-- Exact projected speed constraint. This controls the *integral* of
|b′| even when the velocity is nowhere uniformly close to e′. -/
theorem sphere_tangential_deriv {u e du de : ℝ→E} {t : ℝ}
    (hu : HasDerivAt u (du t) t) (he : HasDerivAt e (de t) t)
    (hde : HasDerivAt de (-e t) t) (hd : ‖de t‖=1) :
    2*(deriv (fun s ↦ ⟪u s-e s,de s⟫_ℝ) t + ⟪u t-e t,e t⟫_ℝ)=
      ‖du t‖^2-1-‖du t-de t‖^2 := by
  have d : deriv (fun s ↦ ⟪u s-e s,de s⟫_ℝ) t=⟪u t-e t,-e t⟫_ℝ+⟪du t-de t,de t⟫_ℝ := ((hu.sub he).inner ℝ hde).deriv
  rw [d]
  simp only [inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,hd];ring

def movingKinetic (a b c : ℝ→ℝ) (t : ℝ) : ℝ :=
  (deriv a t-b t)^2+(a t+deriv b t)^2+(deriv c t)^2-((a t)^2+(b t)^2+(c t)^2)
private lemma SqI {f : ℝ→ℝ} (h : MemLp f 2 dμ) :
    IntervalIntegrable (fun x ↦ f x^2) volume 0 period :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr h.integrable_sq

theorem moving_kinetic_identity (a b c : ℝ→ℝ)
    (ha : AbsolutelyContinuousOnInterval a 0 period) (hb : AbsolutelyContinuousOnInterval b 0 period)
    (hda : MemLp (deriv a) 2 dμ) (hdb : MemLp (deriv b) 2 dμ)
    (hc : MemLp c 2 dμ) (hdc : MemLp (deriv c) 2 dμ)
    (pa : a period=a 0) (pb : b period=b 0) :
    (∫ t in (0:ℝ)..period,movingKinetic a b c t) =
       (∫ t in (0:ℝ)..period,(deriv c t)^2-c t^2) +
       (∫ t in (0:ℝ)..period,(deriv a t)^2+(deriv b t+2*a t)^2) -
       4*(∫ t in (0:ℝ)..period,a t^2) := by
  let N (t : ℝ) := (deriv c t)^2-c t^2
  let R (t : ℝ) := (deriv a t)^2+(deriv b t+2*a t)^2
  let A (t : ℝ) := a t^2
  let C (t : ℝ) := deriv a t*b t+a t*deriv b t
  have nI : IntervalIntegrable N volume 0 period := (SqI hdc).sub (SqI hc)
  have rI : IntervalIntegrable R volume 0 period :=
    (SqI hda).add (SqI (hdb.add ((hL2_of_ac ha).const_mul 2)))
  have aI : IntervalIntegrable A volume 0 period := SqI (hL2_of_ac ha)
  have cI : IntervalIntegrable C volume 0 period :=
    (ha.intervalIntegrable_deriv.mul_continuousOn hb.continuousOn).add
      (hb.intervalIntegrable_deriv.continuousOn_mul ha.continuousOn)
  have C0 : (∫ t in (0:ℝ)..period,C t)=0 := by
    change (∫ t in (0:ℝ)..period,deriv a t*b t+a t*deriv b t)=0
    rw [ha.integral_deriv_mul_eq_sub hb,pa,pb,sub_self]
  have rewrite0 (t : ℝ) :
      movingKinetic a b c t=(N t+R t-4*A t)-2*C t := by dsimp [movingKinetic,N,R,A,C];ring
  simp_rw [rewrite0]
  rw [intervalIntegral.integral_sub ((nI.add rI).sub (aI.const_mul 4)) (cI.const_mul 2),
    intervalIntegral.integral_sub (nI.add rI) (aI.const_mul 4), intervalIntegral.integral_add nI rI,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,C0,mul_zero,sub_zero]

theorem moving_kinetic_lower (a b c : ℝ→ℝ)
    (ha : AbsolutelyContinuousOnInterval a 0 period) (hb : AbsolutelyContinuousOnInterval b 0 period)
    (hda : MemLp (deriv a) 2 dμ) (hdb : MemLp (deriv b) 2 dμ)
    (hc : MemLp c 2 dμ) (hdc : MemLp (deriv c) 2 dμ)
    (pa : a period=a 0) (pb : b period=b 0) :
    (∫ t in (0:ℝ)..period,(deriv c t)^2-c t^2)-4*(∫ t in (0:ℝ)..period,a t^2) ≤
      ∫ t in (0:ℝ)..period,movingKinetic a b c t := by
  rw [moving_kinetic_identity a b c ha hb hda hdb hc hdc pa pb]
  have H := intervalIntegral.integral_nonneg (μ:=volume) (a:=(0:ℝ)) (b:=period)
    (by positivity) (fun t _ ↦ add_nonneg (sq_nonneg (deriv a t)) (sq_nonneg (deriv b t+2*a t)))
  linarith

#print axioms sphere_radial_coordinate
#print axioms sphere_tangential_deriv
#print axioms moving_kinetic_identity
#print axioms moving_kinetic_lower
end
end KiwiLean.S0002.Spectral
