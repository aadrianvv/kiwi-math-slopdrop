import KiwiLean.R033.MovingCompactPrice
import KiwiLean.R033.ExteriorRatio

/-! A moving wall with fixed exponential envelope only needs compact
convergence. The far-tail comparison uses a single uniform shave. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem moving_exterior_soft_limit (F : FBM.{0} (1/2)) {l : ℕ → ℝ} {K : ℕ → ℕ}
    (wide : ∀ n, l n ≤ reverseClock 0 1) (cover : ∀ n, reverseClock 0 (K n) ≤ l n)
    (grow : Tendsto l atTop atBot) {D : ℝ} (dp : 0 ≤ D) {g : C(ℝ,ℝ)} {u : ℕ → C(ℝ,ℝ)}
    (lim : Tendsto u atTop (𝓝 g))
    (band : ∀ n t, t ≤ 0 → |u n t| ≤ exteriorCap D t) :
    ∃ c : ℝ, Tendsto (fun n => exteriorPrice F (l n) (K n) (u n) /
      exteriorPrice F (l n) (K n) (exteriorCap D)) atTop (𝓝 c) := by
  obtain ⟨P,p⟩ := exterior_histories F wide cover grow dp
  obtain ⟨B,bn,shave⟩ := reverseWindow_shave F
  apply limit_by_outer_bounds
  intro ε ep
  let δ := min 1 (ε/(B+1))
  have pos : 0 < δ := by unfold δ; positivity
  have cost : B*δ ≤ ε := by
    refine le_trans (b := (B+1)*δ) (mul_le_mul_of_nonneg_right (by linarith) pos.le) ?_
    exact (le_div_iff₀' (by positivity : 0 < B+1)).mp (min_le_right ..)
  obtain ⟨J,_,mar⟩ := reverse_shave_width (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) dp) pos
  let d := min (reverseClock 0 1) (-J)
  let f := exteriorCap D
  let b := radialShave 0 (1/4) δ f
  have fp (t) : 0 ≤ f t := exteriorCap_nonneg dp t
  have le (n t) (ht : t ≤ 0) : u n t ≤ f t := (le_abs_self _).trans (band n t ht)
  have cut (n t) (ht : t ≤ 0) (td : t < d) : b t ≤ u n t := by
    have far : J ≤ |t-0| := by
      rw [sub_zero,abs_of_nonpos ht]
      linarith only [td.trans_le (min_le_right ..)]
    have sh := far_shave_dominates (by norm_num : (0:ℝ)<1/4) (by positivity) mar far f
    rw [sub_zero,abs_of_nonpos ht,show -(2*(1/4:ℝ)) * -t = t/2 by ring] at sh
    have h := (neg_le_abs _).trans (band n t ht)
    unfold f exteriorCap at sh h
    exact sh.trans (by linarith only [h,exp_pos (t/2)])
  obtain ⟨c,lim⟩ := p.moving_compact_price (exteriorCap_cont D) (fun t _ => fp t) lim
    (show d ≤ reverseClock 0 1 from min_le_left ..)
  refine ⟨_,c,lim,?_⟩
  filter_upwards [grow.eventually_le_atBot d] with n hn
  let W := reverseWindowMeasure F (K n)
  let A := reverseWindowEvent F (l n) 0 (K n) f
  let B' := reverseWindowEvent F (l n) 0 (K n) b
  let E := reverseWindowEvent F (l n) 0 (K n) (u n)
  let T := (fun w => reverseWindowHistory F (l n) 0 (K n) w 0) ⁻¹' terminalTest d 0 (u n)
  have left : E ⊆ A ∩ T := fun _ hz => ⟨fun t ht => (hz t ht).trans (le n t ht.2),
    fun t ht => hz t ⟨hn.trans ht.1,ht.2⟩⟩
  have right : A ∩ T ⊆ E ∪ (A \ B') := by
    intro w hw
    by_cases h : w ∈ B'
    · left
      intro t ht
      rcases lt_or_ge t d with e|e
      · exact (h t ht).trans (cut n t ht.2 e)
      exact hw.2 t ⟨e,ht.2⟩
    exact Or.inr ⟨hw.1,h⟩
  have sub : B' ⊆ A := fun _ hw t ht =>
    (hw t ht).trans (sub_le_self _ (mul_nonneg pos.le (exp_pos _).le))
  have paid : (1-B*δ)*W.real A ≤ W.real B' := shave (wide n) (cover n)
    f (exteriorCap_cont D) (fun t _ => fp t) 0 δ ⟨pos.le,min_le_left ..⟩
  have mass : 0 < W.real A := reverseWindow_mass F (wide n) (cover n) (exteriorCap_cont D)
    (fun t _ => fp t)
  rw [p.price n 0 (terminalTest_meas ..)]
  change W.real E / W.real A ≤ W.real (A ∩ T) / W.real A ∧
    W.real (A ∩ T) / W.real A ≤ W.real E / W.real A + ε
  refine ⟨div_le_div_of_nonneg_right (measureReal_mono left) mass.le,?_⟩
  apply (div_le_div_of_nonneg_right ((measureReal_mono right).trans (measureReal_union_le ..))
    mass.le).trans
  rw [add_div,measureReal_sdiff sub (reverseWindowEvent_meas ..)]
  exact add_le_add le_rfl ((div_le_iff₀ mass).mpr
    (by linarith only [paid,mul_le_mul_of_nonneg_right cost mass.le]))

theorem moving_exterior_ratio_limit (F : FBM.{0} (1/2)) {l : ℕ → ℝ} {K : ℕ → ℕ}
    (wide : ∀ n, l n ≤ reverseClock 0 1) (cover : ∀ n, reverseClock 0 (K n) ≤ l n)
    (grow : Tendsto l atTop atBot) {D : ℝ} (dp : 0 ≤ D) {g : C(ℝ,ℝ)} {u : ℕ → C(ℝ,ℝ)}
    (lim : Tendsto u atTop (𝓝 g))
    (band : ∀ n t, t ≤ 0 → |u n t| ≤ exteriorCap D t) :
    ∃ c : ℝ, Tendsto (fun n => exteriorPrice F (l n) (K n) (u n) /
      exteriorPrice F (l n) (K n) 0) atTop (𝓝 c) := by
  obtain ⟨C,_,pay⟩ := exterior_ratio_upper
  obtain ⟨c,lim⟩ := moving_exterior_soft_limit F wide cover grow dp lim band
  obtain ⟨b,lim0⟩ := exterior_soft_limit F wide cover grow dp (g:=0) continuous_const
    (fun t _ => by simpa using exteriorCap_nonneg dp t)
  have pos (n) : 0 < exteriorPrice F (l n) (K n) (exteriorCap D) :=
    reverseWindow_mass F (wide n) (cover n) (exteriorCap_cont D)
      (fun t _ => exteriorCap_nonneg dp t)
  have bp : 0 < b := by
    apply (inv_pos.mpr (exp_pos (C*D))).trans_le
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim0
    refine Eventually.of_forall fun n => (le_div_iff₀ (pos n)).mpr
      ((inv_mul_le_iff₀ (exp_pos _)).mpr ?_)
    exact pay F (wide n) (cover n) dp _ (exteriorCap_cont _) (fun _ _ => le_rfl)
  refine ⟨_,(lim.div lim0 bp.ne').congr ?_⟩
  intro n
  exact div_div_div_cancel_right₀ (pos n).ne' _ _


#print axioms moving_exterior_ratio_limit
end KiwiLean.R033
