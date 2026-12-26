import KiwiLean.R007.CuspPath

/-! # The common exponent is the infimum of finite-interval costs for any continuous version -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal Classical Topology

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {G : ℝ → Ω → ℝ}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}

theorem CuspProcess.interval_price (h : CuspProcess P G)
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) Q)
    (a : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    P.real {w | ∀ t ∈ Icc a (a+T), 0 ≤ G t w} = Q.real (freeGrid J T) := by
  let X (s : ℝ) := ⇑(J (load s))
  let Y (s : ℝ) (w : Ω) := -G s w
  let t (i : ℚ) := KiwiLean.P4a.grid T i
  let u (i : ℚ) := a + t i
  have he (i j : ℚ) : cov[Y (u i),Y (u j); P] = cov[X (t i),X (t j); Q] := by
    have hh := h.negative.cov (u i) (u j)
    unfold X Y
    rw [hh,eval_cov law,load_inner]
    simp only [u,add_sub_add_left_eq_sub,covariance]
  have hx : IsGaussianProcess X Q := eval_process law load
  have hm (s : ℝ) : Measurable (X s) := eval_meas J _
  have hz (s : ℝ) : (∫ w, X s w ∂Q) = 0 := eval_mean law _
  have hy : CuspProcess P Y := h.negative
  rw [h.interval a ht]
  exact le_antisymm (grid_probability hy.gauss hy.meas hy.mean hx hm hz u t he)
    (grid_probability hx hm hz hy.gauss hy.meas hy.mean t u (fun i j => (he i j).symm))

theorem CuspProcess.free_price (h : CuspProcess P G)
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) Q) {T : ℝ} (ht : 0 ≤ T) :
    survival P G T = Q.real (freeGrid J T) := by
  simpa only [zero_add,survival] using h.interval_price law 0 ht

theorem CuspProcess.association (h : CuspProcess P G)
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) Q)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    survival P G s * survival P G t ≤ survival P G (s+t) := by
  have := h.gauss.isProbabilityMeasure
  let A (a b : ℝ) := {w | ∀ i : ℚ, -G (a+KiwiLean.P4a.grid b i) w ≤ 0}
  have hp (a b : ℝ) (hb : 0 ≤ b) : survival P G b = P.real (A a b) := by
    rw [h.free_price law hb,←h.interval_price law a hb,h.interval a hb]
  rw [hp 0 s hs,hp s t ht]
  have hn := h.negative
  have hh (i j : ℝ) : 0 ≤ cov[fun w => -G i w,fun w => -G j w;P] := by
    rw [hn.cov]
    positivity
  have hu : P.real (A 0 s)*P.real (A s t) ≤ P.real (A 0 s ∩ A s t) :=
    countable_association hn.gauss hn.meas hn.mean hh
      (fun i => 0+KiwiLean.P4a.grid s i) (fun i => s+KiwiLean.P4a.grid t i)
      (fun _ => 0) (fun _ => 0)
  apply hu.trans
  unfold A survival
  rw [←h.interval 0 hs,←h.interval s ht,zero_add]
  refine measureReal_mono ?_
  intro w hw x hx
  rcases le_total x s with h'|h'
  · exact hw.1 _ ⟨hx.1,h'⟩
  exact hw.2 _ ⟨h',hx.2⟩

theorem CuspProcess.persistence {θ D : ℝ} (h : CuspProcess P G)
    (hd : 0 < D) (pref : StationaryPrefactor θ D) :
    Tendsto (fun t => exp (θ*t)*survival P G t) atTop (𝓝 D) ∧
      (∀ t, 0 < survival P G t) ∧
      IsGLB ((fun t => -log (survival P G t)/t) '' Ioi 0) θ := by
  obtain ⟨Ω',m,Q,p,J,law⟩ := exists_family Driving
  have ht : Tendsto (fun t => exp (θ*t)*survival P G t) atTop (𝓝 D) := by
    apply (pref law).1.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h'
    rw [h.free_price law h']
  have := h.gauss.isProbabilityMeasure
  have hm : Antitone (survival P G) := by
    intro x y hxy
    exact measureReal_mono (fun _ hw a ha => hw a ⟨ha.1,ha.2.trans hxy⟩)
  exact ⟨ht,persistence_inf hd ht hm (h.association law)⟩

#print axioms CuspProcess.persistence
end KiwiLean.R007.Gaussian
