import KiwiLean.R033.ExteriorCompactPrice
import KiwiLean.R033.NegativeLimitCompacts

/-! Under a deterministic exponential envelope at one edge, a second
barrier bounded in absolute value by the envelope has a limiting
conditional probability on the entire growing interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def exteriorPrice (F : FBM (1/2)) (l : ℝ) (K : ℕ) (g : ℝ → ℝ) :=
  (reverseWindowMeasure F K).real (reverseWindowEvent F l 0 K g)

def exteriorCap (D t : ℝ) := D * exp (t/2)

theorem exteriorCap_cont (D : ℝ) : Continuous (exteriorCap D) := by
  unfold exteriorCap; fun_prop

theorem exteriorCap_nonneg {D : ℝ} (dp : 0 ≤ D) (t : ℝ) : 0 ≤ exteriorCap D t :=
  mul_nonneg dp (exp_pos _).le

theorem exterior_histories (F : FBM.{0} (1/2)) {l : ℕ → ℝ} {K : ℕ → ℕ}
    (wide : ∀ n, l n ≤ reverseClock 0 1) (cover : ∀ n, reverseClock 0 (K n) ≤ l n)
    (grow : Tendsto l atTop atBot) {D : ℝ} (dp : 0 ≤ D) :
    ∃ P, WindowHistories F P 0 l K (fun _ => exteriorCap D) := by
  have law (n : ℕ) :
      ∃ U : ProbabilityMeasure ReverseHistory,
      MeasurePreserving (reverseWindowHistory F (l n) 0 (K n))
        (ProbabilityTheory.cond (reverseWindowMeasure F (K n))
          (reverseWindowEvent F (l n) 0 (K n) (exteriorCap D))) (U : Measure _) := by
    have mass := reverseWindow_mass F (wide n) (cover n) (exteriorCap_cont D)
      (fun t _ => exteriorCap_nonneg dp t)
    let W := reverseWindowMeasure F (K n)
    let A := reverseWindowEvent F (l n) 0 (K n) (exteriorCap D)
    have nz : W A ≠ 0 := fun z => mass.ne' ((measureReal_eq_zero_iff).mpr z)
    let _ : IsProbabilityMeasure (ProbabilityTheory.cond W A) := cond_isProbabilityMeasure nz
    have m := reverseWindowHistory_meas F (l n) 0 (K n)
    exact ⟨⟨(ProbabilityTheory.cond W A).map _,(Measure.isProbabilityMeasure_map_iff
      m.aemeasurable).mpr inferInstance⟩,m,rfl⟩
  choose P hp using law
  exact ⟨P,wide,cover,grow,fun _ => exteriorCap_cont D,fun _ t _ => exteriorCap_nonneg dp t,hp⟩

theorem exterior_soft_limit (F : FBM.{0} (1/2)) {l : ℕ → ℝ} {K : ℕ → ℕ}
    (wide : ∀ n, l n ≤ reverseClock 0 1) (cover : ∀ n, reverseClock 0 (K n) ≤ l n)
    (grow : Tendsto l atTop atBot) {D : ℝ} (dp : 0 ≤ D) {g : ℝ → ℝ} (cg : Continuous g)
    (band : ∀ t, t ≤ 0 → |g t| ≤ exteriorCap D t) :
    ∃ c : ℝ, Tendsto (fun n => exteriorPrice F (l n) (K n) g /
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
  have le (t) (ht : t ≤ 0) : g t ≤ f t := (le_abs_self _).trans (band t ht)
  have cut (t) (ht : t ≤ 0) (td : t < d) : b t ≤ g t := by
    have far : J ≤ |t-0| := by
      rw [sub_zero,abs_of_nonpos ht]
      linarith only [td.trans_le (min_le_right ..)]
    have sh := far_shave_dominates (by norm_num : (0:ℝ)<1/4) (by positivity) mar far f
    rw [sub_zero,abs_of_nonpos ht,show -(2*(1/4:ℝ)) * -t = t/2 by ring] at sh
    have h := (neg_le_abs _).trans (band t ht)
    unfold f exteriorCap at sh h
    exact sh.trans (by linarith only [h,exp_pos (t/2)])
  obtain ⟨c,lim⟩ := p.compact_price (exteriorCap_cont D) (fun t _ => fp t) cg
    (show d ≤ reverseClock 0 1 from min_le_left ..)
  refine ⟨_,c,lim,?_⟩
  filter_upwards [grow.eventually_le_atBot d] with n hn
  let W := reverseWindowMeasure F (K n)
  let A := reverseWindowEvent F (l n) 0 (K n) f
  let B' := reverseWindowEvent F (l n) 0 (K n) b
  let E := reverseWindowEvent F (l n) 0 (K n) g
  let T := (fun w => reverseWindowHistory F (l n) 0 (K n) w 0) ⁻¹' terminalTest d 0 g
  have left : E ⊆ A ∩ T := fun _ hz => ⟨fun t ht => (hz t ht).trans (le t ht.2),
    fun t ht => hz t ⟨hn.trans ht.1,ht.2⟩⟩
  have right : A ∩ T ⊆ E ∪ (A \ B') := by
    intro w hw
    by_cases h : w ∈ B'
    · left
      intro t ht
      rcases lt_or_ge t d with e|e
      · exact (h t ht).trans (cut t ht.2 e)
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

#print axioms exterior_soft_limit
end KiwiLean.R033
