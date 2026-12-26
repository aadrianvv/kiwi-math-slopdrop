import KiwiLean.R033.DoubleEdges
import KiwiLean.R033.DoubleConditional

/-! A common height cut and a small shave give the margin on all
remote points of either truncated window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem double_aux_price (F : FBM.{0} (1/2)) (G : PathLaw stationary) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, G.μ.real (exteriorEnvelope G R)ᶜ ≤ ε := by
  have sm : Summable (fun k : ℕ => G.μ.real (exteriorEnvelope G k)ᶜ) := by
    simpa only [zero_mul,exp_zero,mul_one] using exteriorEnvelope_summable F G (le_refl 0)
  exact sm.tendsto_atTop_zero.eventually_le_const ep

theorem double_end_price (F : FBM.{0} (1/2)) {D ε : ℝ} (dp : 0 ≤ D) (ep : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∃ J : ℝ, 0 ≤ J ∧ ∀ {l : ℝ} {K : ℕ},
      l ≤ reverseClock 0 1 → reverseClock 0 K ≤ l →
      let U := ProbabilityTheory.cond (reverseWindowMeasure F K)
        (reverseWindowEvent F l 0 K (exteriorCap D))
      U.real (doubleEndGood F l K J R)ᶜ ≤ ε := by
  obtain ⟨C,_,price⟩ := reverseWindow_posterior F
  obtain ⟨B,bn,shave⟩ := reverseWindow_shave F
  let δ := min 1 ((ε/2)/(B+1))
  have pos : 0 < δ := by unfold δ; positivity
  have bd : B*δ ≤ ε/2 := by
    refine le_trans (b := (B+1)*δ) (mul_le_mul_of_nonneg_right (by linarith) pos.le) ?_
    exact (le_div_iff₀' (by positivity : 0 < B+1)).mp (min_le_right ..)
  have lim : Tendsto (fun m : ℕ => C/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_le_const (half_pos ep),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ))] with R cr rp
  obtain ⟨J,jp,margin⟩ := reverse_shave_width
    (by positivity : 0 ≤ D+2*exp 1*R) pos
  refine ⟨J,jp,?_⟩
  intro l K wide cover U
  let A := reverseWindowEvent F l 0 K (exteriorCap D)
  let W := reverseWindowMeasure F K
  let H := reverseWindowHeight F l 0 K 0
  let E := reverseWindowEvent F l 0 K (radialShave 0 (1/4) δ (exteriorCap D))
  have ma : MeasurableSet A := reverseWindowEvent_meas ..
  have ap : 0 < W.real A := reverseWindow_mass F wide cover (exteriorCap_cont D)
    (fun t _ => exteriorCap_nonneg dp t)
  have sub : A ∩ (doubleEndGood F l K J R)ᶜ ⊆ (A ∩ {w | (R:ℝ) ≤ H w}) ∪ (A \ E) := by
    rintro w ⟨hw,bad⟩
    by_cases hw' : w ∈ E
    · refine Or.inl ⟨hw,le_of_not_ge fun sm => bad ⟨sm,?_⟩⟩
      intro t ht
      have tn : t ≤ 0 := ht.2.trans (neg_nonpos.mpr jp)
      have far : J ≤ |t-0| := by
        rw [sub_zero,abs_of_nonpos tn]
        linarith only [ht.2]
      have m := far_shave_dominates (by norm_num : (0:ℝ) < 1/4) (by positivity)
        margin far (exteriorCap D)
      rw [sub_zero,abs_of_nonpos tn,show -(2*(1/4:ℝ)) * -t = t/2 by ring] at m
      apply (hw' _ ⟨ht.1,tn⟩).trans
      unfold exteriorCap at m
      exact m.trans (by linarith only [exp_pos (t/2)])
    exact Or.inr ⟨hw,hw'⟩
  obtain ⟨int,cost⟩ := price wide cover (exteriorCap_cont D)
    (fun t _ => exteriorCap_nonneg dp t) 0
  have mark : W.real (A ∩ {w | (R:ℝ) ≤ H w})/W.real A ≤ ε/2 := by
    have I := mul_meas_ge_le_integral_of_nonneg (μ := W.restrict A) (f := H)
      (ae_of_all _ (reverseWindowHeight_nonneg F l 0 K 0)) int.integrableOn (R:ℝ)
    rw [measureReal_restrict_apply' ma,inter_comm] at I
    apply le_trans _ cr
    apply (le_div_iff₀ rp).mpr
    rw [mul_comm,←mul_div_assoc]
    exact (div_le_div_of_nonneg_right I ap.le).trans cost
  have paid : (1-B*δ)*W.real A ≤ W.real E := shave wide cover _ (exteriorCap_cont D)
    (fun t _ => exteriorCap_nonneg dp t) 0 δ ⟨pos.le,min_le_left ..⟩
  have loss : W.real (A \ E)/W.real A ≤ ε/2 := by
    have le : E ⊆ A := fun _ h t ht =>
      (h t ht).trans (sub_le_self _ (mul_nonneg pos.le (exp_pos _).le))
    rw [measureReal_sdiff le (reverseWindowEvent_meas ..)]
    apply (div_le_iff₀ ap).mpr
    linarith only [paid,mul_le_mul_of_nonneg_right bd ap.le]
  have eq (S) : U.real S = W.real (A ∩ S) / W.real A := by
    rw [measureReal_def,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm]
    rw [←div_eq_mul_inv]; rfl
  rw [eq]
  apply (div_le_div_of_nonneg_right ((measureReal_mono sub).trans
    (measureReal_union_le ..)) ap.le).trans
  rw [add_div]
  exact (add_le_add mark loss).trans_eq (add_halves ε)

#print axioms double_end_price
end KiwiLean.R033
