import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic

/-! # Hurwitz omission for locally uniform limits
If a holomorphic approximating sequence misses a value, a locally uniform
nonconstant limit misses it as well. A small boundary circle avoids the
isolated zero of the putative limit; compare *reciprocals* via the maximum
modulus principle. No zero-count or argument principle is assumed. -/
namespace KiwiLean.R405
open Set Filter Metric Topology Complex

theorem hurwitz_zero_omission {U : Set ℂ} (hU : IsOpen U) {a:ℂ} (ha : a∈U)
    {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (hnc : ¬∀ᶠ z in 𝓝 a, g z=0)
    (hF : ∀ᶠ j in atTop, ∀z∈U, AnalyticAt ℂ (F j) z ∧ F j z≠0)
    (hlim : TendstoLocallyUniformlyOn F g atTop U) : g a ≠ 0 := by
  have E := (hg a ha).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnc
  have EB : ∀ᶠ z in 𝓝 a, z∈U ∧ (z≠a → g z≠0) := by
    filter_upwards [hU.mem_nhds ha,eventually_nhdsWithin_iff.mp E] with z hz he
    exact ⟨hz,he⟩
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp EB
  let r := R/2
  have hr : 0<r := half_pos hR
  have hrR : r<R := half_lt_self hR
  have hc : closedBall a r ⊆ U := fun z hz => (hball (lt_of_le_of_lt hz hrR)).1
  have hs : sphere a r ⊆ U := sphere_subset_closedBall.trans hc
  have hns {z:ℂ} (hz:z∈sphere a r) : g z≠0 := by
    apply (hball (show z∈ball a R from hz.trans_lt hrR)).2
    rintro rfl
    have hh : dist z z=r := hz
    rw [dist_self] at hh
    exact hr.ne hh
  have sn : (sphere a r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  obtain ⟨b,hb,hmin⟩ := (isCompact_sphere a r).exists_isMinOn sn
    ((hg.continuousOn.mono hs).norm)
  have hd : 0<‖g b‖/2 := half_pos (norm_pos_iff.mpr (hns hb))
  have ul := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere a r)).mp (hlim.mono hs)
  have ev : ∀ᶠ j in atTop, ‖g b‖/2 ≤ ‖F j a‖ := by
    filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp ul _ hd] with j hj hclose
    have diff : DifferentiableOn ℂ (fun w => (F j w)⁻¹) U :=
      fun z hz => ((hj z hz).1.differentiableAt.inv (hj z hz).2).differentiableWithinAt
    have lo {w} (hw:w∈sphere a r) : ‖g b‖/2 ≤ ‖F j w‖ := by
      have hh := hclose w hw
      rw [dist_eq_norm] at hh
      have hm : ‖g b‖ ≤ ‖g w‖ := hmin hw
      linarith [norm_sub_norm_le (g w) (F j w)]
    have hi := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (diff.diffContOnCl_ball hc)
      (C:=(‖g b‖/2)⁻¹) (fun w hw => by
        rw [frontier_ball a hr.ne'] at hw
        rw [norm_inv]; exact inv_anti₀ hd (lo hw))
      (subset_closure (mem_ball_self hr))
    rw [norm_inv] at hi
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hj a ha).2) hd).mp hi
  have bound : ‖g b‖/2 ≤ ‖g a‖ := ge_of_tendsto (hlim.tendsto_at ha).norm ev
  intro ha0
  rw [ha0,norm_zero] at bound
  exact hd.not_ge bound

/-- An entire connected-domain version, formulated at any omitted affine value.
The sole alternative is the expected constant limit, not a boundary-valued
nonconstant holomorphic map. -/
theorem hurwitz_omitted_value {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {v : ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (hF : ∀ᶠ j in atTop, ∀z∈U, AnalyticAt ℂ (F j) z ∧ F j z≠v)
    (hlim : TendstoLocallyUniformlyOn F g atTop U) :
    (∀z∈U, g z=v) ∨ ∀z∈U, g z≠v := by
  classical
  by_cases H : ∀z∈U, g z=v
  · exact Or.inl H
  right
  intro a ha hv
  let T (w:ℂ) := w-v
  have hn : ¬∀ᶠ z in 𝓝 a, T (g z)=0 := by
    intro he
    apply H
    intro z hz
    have hz0 := (hg.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hc ha (show (fun w => g w-v) =ᶠ[𝓝 a] 0 from he) hz
    exact sub_eq_zero.mp hz0
  have htrans : UniformContinuous T := uniformContinuous_id.sub uniformContinuous_const
  have C := hurwitz_zero_omission hU ha (g:=T ∘ g) (F:=fun j => T ∘ F j)
    (hg.sub analyticOnNhd_const) hn (hF.mono fun j h z hz =>
      ⟨(h z hz).1.sub analyticAt_const,sub_ne_zero.mpr (h z hz).2⟩)
    (htrans.comp_tendstoLocallyUniformlyOn hlim)
  exact C (sub_eq_zero.mpr hv)

#print axioms hurwitz_zero_omission
#print axioms hurwitz_omitted_value
end KiwiLean.R405
