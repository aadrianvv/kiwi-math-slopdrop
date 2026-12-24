import KiwiLean.S0002.GaugeLengthUpper
import KiwiLean.S0002.RoundLoopLipschitz
import KiwiLean.S0002.AntipodalExtension

/-! Opposite direction: each actual round-speed loop produces a physical
antipodal half-path, with doubled variation no larger than its actual
induced integral. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory NormedSpace Metric
open _root_.KiwiLean.S0002.Pullback GaugeMetric
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem actual_loop_upper (N : AddGroupNorm E) (F : E→ℝ) (ε : ℝ)
    (hF : ContDiff ℝ 1 F) (even : ∀ x,F (-x)=F x) (eqN : ∀ x,N x=Pullback.gauge F ε x)
    (hom : ∀ r : ℝ,∀ x : E,N (r • x)=|r| * N x)
    {K : ℝ≥0} (up : ∀ x : E,N x≤K*‖x‖)
    (unit : ∀ x : E,‖x‖=1→N (radial F ε x)=1)
    (c : RoundSpeedLoop E) :
    ∃ w : ℝ→Space N, ContinuousOn w (Icc 0 π) ∧ BoundedVariationOn w (Icc 0 π) ∧
      (∀t∈Icc 0 π,N (toRound N (w t))=1) ∧ w π = -w 0 ∧
      2*(eVariationOn w (Icc 0 π)).toReal ≤ inducedLength F ε c := by
  let P := toPhysical N ∘ radial F ε
  let w := P ∘ c.curve
  have lip := round_loop_lipschitz c
  have hs : ContDiff ℝ 1 (radial F ε) := (contDiff_const.mul hF).exp.smul contDiff_id
  obtain ⟨C,hC⟩ := hs.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall (0:E) 1) (isCompact_closedBall _ _)
  have maps : MapsTo c.curve (Icc 0 (2*π)) (closedBall (0:E) 1) := by
    intro t ht; simp [mem_closedBall,dist_zero_right,c.unit]
  have lv := hC.comp lip maps
  have lp : LipschitzWith K (toPhysical N) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [physical_dist,dist_eq_norm]; exact up _
  have lw := lp.comp_lipschitzOnWith lv
  have small : Icc (0:ℝ) π ⊆ Icc 0 (2*π) := Icc_subset_Icc le_rfl (by linarith [pi_pos])
  have wlip := lw.mono small
  have bvId : BoundedVariationOn (id : ℝ→ℝ) (Icc 0 π) := (monotone_id.monotoneOn (Icc 0 π)).boundedVariationOn (C:=π) (fun x hx ↦ by simpa [abs_of_nonneg hx.1] using hx.2)
  have wBV : BoundedVariationOn w (Icc 0 π) := wlip.comp_boundedVariationOn (fun _ hx ↦ hx) bvId
  refine ⟨w,wlip.continuousOn,wBV,?_,?_,?_⟩
  · intro t ht; change N (toRound N (toPhysical N (radial F ε (c.curve t))))=1
    rw [toRound_toPhysical];exact unit _ (c.unit t)
  · have H := c.anti 0
    rw [zero_add] at H
    change P (c.curve π)= -P (c.curve 0)
    rw [H]; simp [P,radial,even,smul_neg,toPhysical]; rfl
  have Pe : ∀x y : E,edist (P (-x)) (P (-y))=edist (P x) (P y) := by
    intro x y
    have E (z : E) : P (-z)= -P z := by simp [P,radial,even,smul_neg,toPhysical]; rfl
    rw [E,E,edist_dist,edist_dist,dist_neg_neg]
  have ehalf : c.curve π = -c.curve 0 := by simpa using c.anti 0
  have sub : EqOn (alternating pi_pos c.curve) c.curve (Icc 0 (2*π)) := by
    intro t ht
    by_cases h : t≤π
    · exact alternating_first pi_pos c.curve ehalf ⟨ht.1,h⟩
    · have h' := alternating_second pi_pos c.curve ehalf ⟨(le_of_not_ge h),ht.2⟩
      rw [h']; have H := c.anti (t-π); rw [sub_add_cancel] at H; exact H.symm
  have V := alternating_variation pi_pos c.curve ehalf P Pe
  rw [eVariationOn.congr sub.comp_left] at V
  have B := physical_variation_le_integral N hom up (by positivity : 0≤2*π) lv
  have I : (0:ℝ) ≤ inducedLength F ε c := intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ by unfold Pullback.gauge; positivity)
  simp only [eqN] at B
  change eVariationOn w (Icc 0 (2*π)) ≤ ENNReal.ofReal (inducedLength F ε c) at B
  rw [V] at B
  have T := ENNReal.toReal_mono ENNReal.ofReal_ne_top B
  rw [ENNReal.toReal_ofReal I,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at T
  exact T

#print axioms actual_loop_upper
end
end KiwiLean.S0002.Arclength
