import KiwiLean.S0002.GaugeLengthUpper
import KiwiLean.S0002.AntipodalExtension
import KiwiLean.S0002.RadialPullback

/-! Not every trial path has constant round speed. This separate genuine
upper bound works for every smooth unit-sphere antiperiodic trial. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory NormedSpace Metric
open _root_.KiwiLean.S0002.Pullback GaugeMetric
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem smooth_path_upper (N : AddGroupNorm E) (F : E→ℝ) (ε : ℝ)
    (hF : ContDiff ℝ 1 F) (even : ∀ x,F (-x)=F x) (eqN : ∀ x,N x=Pullback.gauge F ε x)
    (hom : ∀ r : ℝ,∀ x : E,N (r • x)=|r| * N x)
    {K : ℝ≥0} (up : ∀ x : E,N x≤K*‖x‖)
    (unit : ∀ x : E,‖x‖=1→N (radial F ε x)=1)
    (u : ℝ→E) (us : ContDiff ℝ 1 u) (uu : ∀ t,‖u t‖=1) (ua : Function.Antiperiodic u π) :
    ∃ w : ℝ→Space N, ContinuousOn w (Icc 0 π) ∧ BoundedVariationOn w (Icc 0 π) ∧
      (∀t∈Icc 0 π,N (toRound N (w t))=1) ∧ w π = -w 0 ∧
      2*(eVariationOn w (Icc 0 π)).toReal ≤ ∫ t in (0:ℝ)..2*π,Pullback.gauge F ε (deriv (fun x ↦ radial F ε (u x)) t) := by
  let P := toPhysical N ∘ radial F ε
  let w := P ∘ u
  have hs : ContDiff ℝ 1 (radial F ε) := (contDiff_const.mul hF).exp.smul contDiff_id
  obtain ⟨C,lv⟩ := (hs.comp us).contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (0:ℝ) (2*π)) isCompact_Icc
  have lp : LipschitzWith K (toPhysical N) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [physical_dist,dist_eq_norm]; exact up _
  have lw := lp.comp_lipschitzOnWith lv
  have small : Icc (0:ℝ) π ⊆ Icc 0 (2*π) := Icc_subset_Icc le_rfl (by linarith [pi_pos])
  have wlip := lw.mono small
  have bvId : BoundedVariationOn (id : ℝ→ℝ) (Icc 0 π) := (monotone_id.monotoneOn (Icc 0 π)).boundedVariationOn (C:=π) (fun x hx ↦ by simpa [abs_of_nonneg hx.1] using hx.2)
  have wBV : BoundedVariationOn w (Icc 0 π) := wlip.comp_boundedVariationOn (fun _ hx ↦ hx) bvId
  refine ⟨w,wlip.continuousOn,wBV,?_,?_,?_⟩
  · intro t ht; change N (toRound N (toPhysical N (radial F ε (u t))))=1
    rw [toRound_toPhysical];exact unit _ (uu t)
  · have H := ua 0
    rw [zero_add] at H
    change P (u π)= -P (u 0)
    rw [H]; simp [P,radial,even,smul_neg,toPhysical];rfl
  have Pe : ∀x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y) := by
    intro x y
    have E (z : E) : P (-z)= -P z := by simp [P,radial,even,smul_neg,toPhysical];rfl
    rw [E,E,edist_dist,edist_dist,dist_neg_neg]
  have ehalf : u π = -u 0 := by simpa using ua 0
  have sub : EqOn (alternating pi_pos u) u (Icc 0 (2*π)) := by
    intro t ht
    by_cases h : t≤π
    · exact alternating_first pi_pos u ehalf ⟨ht.1,h⟩
    · have h' := alternating_second pi_pos u ehalf ⟨(le_of_not_ge h),ht.2⟩
      rw [h']; have H := ua (t-π); rw [sub_add_cancel] at H; exact H.symm
  have V := alternating_variation pi_pos u ehalf P Pe
  rw [eVariationOn.congr sub.comp_left] at V
  have B := physical_variation_le_integral N hom up (by positivity : 0≤2*π) lv
  have I : 0 ≤ (∫ t in (0:ℝ)..2*π,Pullback.gauge F ε (deriv (fun x ↦ radial F ε (u x)) t)) := intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ by unfold Pullback.gauge; positivity)
  simp only [eqN] at B
  change eVariationOn w (Icc 0 (2*π)) ≤ ENNReal.ofReal _ at B
  rw [V] at B
  have T := ENNReal.toReal_mono ENNReal.ofReal_ne_top B
  change 0 ≤ (∫ t in (0:ℝ)..2*π,Pullback.gauge F ε (deriv (radial F ε ∘ u) t)) at I
  rw [ENNReal.toReal_ofReal I,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at T
  exact T

#print axioms smooth_path_upper
end
end KiwiLean.S0002.Arclength
