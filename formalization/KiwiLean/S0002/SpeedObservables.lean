import KiwiLean.S0002.RadialPullback
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Measurable unit tangent data of a constant-speed absolutely continuous
sphere loop. Every continuous observable on this compact data is integrable. -/
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real Set Filter Metric MeasureTheory NormedSpace
open scoped Topology ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def unitPair (c : RoundSpeedLoop E) (t : ℝ) : E×E := (c.curve t,normalize (deriv c.curve t))
def slope (F : E→ℝ) (p : E×E) := fderiv ℝ F p.1 p.2
def jet₁ (F : E→ℝ) (p : E×E) := F p.1-F p.2
def jet₂ (F : E→ℝ) (p : E×E) := ((jet₁ F p)^2+(slope F p)^2-2*(slope F p)*(fderiv ℝ F p.2 p.1))/2
def speedDensity (F : E→ℝ) (ε : ℝ) (p : E×E) := unitSpeedFactor F p.1 p.2 (slope F p) ε

omit [FiniteDimensional ℝ E] in
theorem unitPair_on (c : RoundSpeedLoop E) : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)),
    unitPair c t ∈ sphere (0:E) 1 ×ˢ sphere (0:E) 1 := by
  filter_upwards [c.speed_ae] with t ht
  have hn : deriv c.curve t ≠ 0 := by intro h;rw [h,norm_zero] at ht;exact c.pos.ne ht
  exact ⟨by simpa [unitPair,mem_sphere,dist_zero_right] using c.unit t,
    by simpa [unitPair,mem_sphere,dist_zero_right] using norm_normalize hn⟩

theorem unitPair_meas (c : RoundSpeedLoop E) :
    AEStronglyMeasurable (unitPair c) (volume.restrict (Ioc 0 (2*π))) := by
  have co : ContinuousOn c.curve (Ioc 0 (2*π)) := c.ac.continuousOn.mono (by
    rw [uIcc_of_le (by positivity : 0 ≤ 2*π)];exact Ioc_subset_Icc_self)
  have cm := co.aestronglyMeasurable (μ:=volume) measurableSet_Ioc
  have dd : StronglyMeasurable (deriv c.curve) := stronglyMeasurable_deriv c.curve
  have dm : StronglyMeasurable (fun t ↦ NormedSpace.normalize (deriv c.curve t)) := by
    unfold NormedSpace.normalize;borelize E;exact (dd.norm.measurable.inv.smul dd.measurable).stronglyMeasurable
  exact cm.prodMk dm.aestronglyMeasurable

theorem observable_integrable (c : RoundSpeedLoop E) {Q : E×E→ℝ} (q : Continuous Q) :
    IntervalIntegrable (fun t ↦ Q (unitPair c t)) volume 0 (2*π) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
  obtain ⟨B,hB⟩ := ((isCompact_sphere (0:E) 1).prod (isCompact_sphere (0:E) 1)).exists_bound_of_continuousOn q.continuousOn
  apply (integrable_const B).mono' (q.comp_aestronglyMeasurable (unitPair_meas c))
  filter_upwards [unitPair_on c] with t ht;exact hB _ ht

omit [FiniteDimensional ℝ E] in
theorem observable_continuity (F : E→ℝ) (hF : ContDiff ℝ 1 F) (ε : ℝ) :
    Continuous (slope F) ∧ Continuous (jet₁ F) ∧ Continuous (jet₂ F) ∧ Continuous (speedDensity F ε) := by
  have dF := hF.continuous_fderiv (by simp)
  have fc := hF.continuous
  have sd : Continuous (slope F) := (dF.comp continuous_fst).clm_apply continuous_snd
  have vd : Continuous (fun p : E×E ↦ fderiv ℝ F p.2 p.1) := (dF.comp continuous_snd).clm_apply continuous_fst
  have j := (fc.comp continuous_fst).sub (fc.comp (continuous_snd : Continuous (Prod.snd : E×E→E)))
  refine ⟨sd,j,?_,?_⟩
  · exact (((j.pow 2).add (sd.pow 2)).sub ((continuous_const.mul sd).mul vd)).div_const 2
  · have den : Continuous (fun p : E×E ↦ denominator (slope F p) ε) := by unfold denominator;fun_prop
    have dn (p : E×E) : denominator (slope F p) ε≠0 := by unfold denominator;positivity
    have sh : Continuous (fun p : E×E ↦ shiftedDirection p.1 p.2 (slope F p) ε) :=
      (den.inv₀ dn).smul (continuous_snd.add ((continuous_const.mul sd).smul continuous_fst))
    exact (continuous_const.mul ((fc.comp continuous_fst).sub (fc.comp sh))).rexp.mul den

#print axioms observable_integrable
#print axioms observable_continuity
end
end KiwiLean.S0002.Pullback
