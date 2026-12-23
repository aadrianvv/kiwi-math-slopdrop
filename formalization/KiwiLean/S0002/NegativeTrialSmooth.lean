import KiwiLean.S0002.NegativeTrialJet

/-! Joint smoothness in the actual small parameter and circle angle;
all square-root denominators are strictly positive globally. -/
namespace KiwiLean.S0002.PhysicalFourier.NegativeTrial
noncomputable section
open Real NormedSpace
open _root_.KiwiLean.S0002.Pullback
open scoped ContDiff

theorem density_joint_smooth : ContDiff ℝ 3 (fun p : ℝ×ℝ => density p.2 p.1) := by
  let j (p : ℝ×ℝ) := p.1*η p.2
  let k (p : ℝ×ℝ) := p.1*η' p.2
  have jS : ContDiff ℝ 3 j := by unfold j η;fun_prop
  have kS : ContDiff ℝ 3 k := by unfold k η';fun_prop
  let den (p : ℝ×ℝ) := trialDen (η p.2) p.1
  have denS : ContDiff ℝ 3 den := (show ContDiff ℝ 3 (fun p : ℝ×ℝ => 1+j p ^2) by fun_prop).sqrt (fun _ => by positivity)
  have dn (p : ℝ×ℝ) : den p≠0 := (trialDen_pos _ _).ne'
  have di := denS.inv dn
  let speed (p : ℝ×ℝ) := trialSpeed (η p.2) (η' p.2) p.1
  have speedS : ContDiff ℝ 3 speed := by
    change ContDiff ℝ 3 (fun p : ℝ×ℝ => Real.sqrt (1+j p^2+k p^2)/(1+j p^2))
    exact ((show ContDiff ℝ 3 (fun p : ℝ×ℝ => 1+j p^2+k p^2) by fun_prop).sqrt (fun _ => by positivity)).div (by fun_prop) (fun _ => by positivity)
  have sn (p : ℝ×ℝ) : speed p≠0 := (trialSpeed_pos _ _ _).ne'
  have bS : ContDiff ℝ 3 (fun p : ℝ×ℝ => b p.2) := by unfold b orbitPoint; fun_prop
  have vS : ContDiff ℝ 3 (fun p : ℝ×ℝ => v p.2) := by unfold v orbitVelocity; fun_prop
  have Us : ContDiff ℝ 3 (fun p : ℝ×ℝ => U p.2 p.1) := by
    change ContDiff ℝ 3 (fun p : ℝ×ℝ => (den p)⁻¹ • (b p.2+j p • n))
    exact di.smul (bS.add (jS.smul contDiff_const))
  have Vs : ContDiff ℝ 3 (fun p : ℝ×ℝ => V p.2 p.1) := by
    change ContDiff ℝ 3 (fun p : ℝ×ℝ => (den p)⁻¹ • v p.2 + (k p/(den p)^3) • n - ((p.1^2*η p.2*η' p.2)/(den p)^3) • b p.2)
    have d3 := denS.pow 3
    have numer : ContDiff ℝ 3 (fun p : ℝ×ℝ => p.1^2*η p.2*η' p.2) := by unfold η η';fun_prop
    exact ((di.smul vS).add ((kS.div d3 (fun p => pow_ne_zero _ (dn p))).smul contDiff_const)).sub ((numer.div d3 (fun p => pow_ne_zero _ (dn p))).smul bS)
  have Zs : ContDiff ℝ 3 (fun p : ℝ×ℝ => Z p.2 p.1) := (speedS.inv sn).smul Vs
  have Ds : ContDiff ℝ 3 (fun p : ℝ×ℝ => D p.2 p.1) := (((q_smooth 4).fderiv_right (m:=3) (by decide)).comp Us).clm_apply Zs
  let J (p : ℝ×ℝ) := p.1*D p.2 p.1
  have Js : ContDiff ℝ 3 J := contDiff_fst.mul Ds
  let R (p : ℝ×ℝ) := shiftedDen (D p.2) p.1
  have Rs : ContDiff ℝ 3 R := (show ContDiff ℝ 3 (fun p : ℝ×ℝ => 1+(J p)^2) by fun_prop).sqrt (fun _ => by positivity)
  have Rn (p : ℝ×ℝ) : R p≠0 := by unfold R shiftedDen denominator; positivity
  have Ys : ContDiff ℝ 3 (fun p : ℝ×ℝ => Y p.2 p.1) := (Rs.inv Rn).smul (Zs.add (Js.smul Us))
  have As : ContDiff ℝ 3 (fun p : ℝ×ℝ => A p.2 p.1) := ((q_smooth 3).comp Us).sub ((q_smooth 3).comp Ys)
  exact ((contDiff_fst.mul As).exp.mul Rs).mul speedS

#print axioms density_joint_smooth
end
end KiwiLean.S0002.PhysicalFourier.NegativeTrial
