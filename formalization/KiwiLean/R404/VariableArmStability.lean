import KiwiLean.R404.VariableArmGuard
import KiwiLean.R404.VariableArmNet

/-! The finite protected patches give an O(s) mismatch estimate for
each fixed guarded comparison. It is valid along every mesh sequence
with signed tilts shrinking to zero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set MeasureTheory Metric Filter GPSMarks GPSQuad PeriodicPlateau Pivotal
open scoped Classical Topology ENNReal

theorem guard_stability {M D K : ℝ} (env : CriticalEnvelope M D) (K1 : 1 ≤ K)
    (uniform : UniformFourBoxWindow 1 K) : GuardStability := by
  intro g s pos small n inf
  let R i := meshRadius (n i)
  have big : Tendsto R atTop atTop := mesh_big.comp inf
  obtain ⟨A,A1,tags⟩ := moving_tags env K1 uniform pos small big
  obtain ⟨r,rp,sep,sub⟩ := guard_radius g
  obtain ⟨C,net⟩ := guard_net g.val.2 rp
  let B i := 2*s i * (C * variableArmCoeff A)
  have vanish : Tendsto B atTop (𝓝 0) := by
    simpa only [B,mul_zero,zero_mul] using (small.const_mul 2).mul_const (C * variableArmCoeff A)
  have fine : ∀ᶠ i in atTop, (4/3:ℝ)/R i < r := by
    have H : Tendsto (fun i => (4/3:ℝ)/R i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop big
    exact H.eventually (eventually_lt_nhds rp)
  have estimate : ∀ᶠ i in atTop, markLaw.real (gapEvent g (s i) (n i)) ≤ B i := by
    filter_upwards [tags,big.eventually net,fine] with i price cells tiny
    obtain ⟨u,lo,diff,law⟩ := price
    obtain ⟨centers,k,size,kp,kr,cover,extract⟩ := cells (mesh_pos (n i))
    apply (measureReal_mono (sub _ (mesh_pos (n i)) _ _ u)).trans
    apply (guard_cost (mesh_pos (n i)) rp _ sep tiny _ _ u lo A1 law centers k size kp kr cover
      extract).trans_eq
    unfold B
    rw [←diff]
    ring
  have realLim : Tendsto (fun i => markLaw.real (gapEvent g (s i) (n i))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanish
      (Eventually.of_forall fun _ => measureReal_nonneg) estimate
  simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_zero,
    ENNReal.ofReal_toReal (measure_ne_top markLaw _)] using
    (ENNReal.continuous_ofReal.tendsto 0).comp realLim

#print axioms guard_stability
end KiwiLean.R404.Triangular.GPSPlane
