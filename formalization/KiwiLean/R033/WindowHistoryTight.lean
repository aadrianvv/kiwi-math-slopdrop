import KiwiLean.R033.WindowTilt

/-! Compactness and vanishing at the remote end from one uniform
posterior moment of the window height. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s C M : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowHistories.outside (p : WindowHistories F P s l K g)
    (bound : WindowHeightBound F C) (m : ℕ) {D : ℝ} (dp : 0 < D)
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B)
    (sub : ∀ i w, reverseWindowHeight F (l i) s (K i) m w ≤ D →
      reverseWindowHistory F (l i) s (K i) w m ∈ B) :
    ∀ᶠ i in atTop, ((P i).map (reverseAt m) : Measure C(ℝ,ℝ)).real Bᶜ ≤ C/D := by
  filter_upwards [p.grow.eventually_le_atBot (reverseClock s m)] with i hi
  let W := reverseWindowMeasure F (K i)
  let A := reverseWindowEvent F (l i) s (K i) (g i)
  let H := reverseWindowHeight F (l i) s (K i) m
  have b := bound (p.wide i) (p.cover i) (g i) (p.cont i) (p.pos i) m hi
  have price := mul_meas_ge_le_integral_of_nonneg (μ:=W.restrict A) (f:=H)
    (ae_of_all _ (reverseWindowHeight_nonneg F (l i) s (K i) m)) b.1.integrableOn D
  rw [measureReal_restrict_apply' (reverseWindowEvent_meas ..),inter_comm] at price

  have incl : A ∩ (fun w => reverseWindowHistory F (l i) s (K i) w m) ⁻¹' Bᶜ ⊆
      A ∩ {z | D ≤ H z} := by
    intro w hw
    exact ⟨hw.1, le_of_not_gt fun h => hw.2 (sub i w h.le)⟩
  rw [p.price i m mb.compl]
  refine (div_le_div_of_nonneg_right (measureReal_mono incl) measureReal_nonneg).trans ?_
  apply (le_div_iff₀ dp).mpr
  calc
    _ = D * W.real (A ∩ {z | D ≤ H z}) / W.real A := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right price measureReal_nonneg).trans b.2

theorem WindowTilt.outside (p : WindowTilt F P s l K g M)
    (bound : WindowHeightBound F C) (m : ℕ) {D : ℝ} (dp : 0 < D)
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B)
    (sub : ∀ i w, reverseWindowHeight F (l i) s (K i) m w ≤ D →
      reverseWindowHistory F (l i) s (K i) w m ∈ B) :
    ∀ᶠ i in atTop, ((P i).map (reverseAt m) : Measure C(ℝ,ℝ)).real Bᶜ ≤ M*C/D := by
  obtain ⟨Q,q,dom⟩ := p.dom
  filter_upwards [q.outside bound m dp mb sub] with i hi
  rw [mul_div_assoc]
  exact (dom i m _ mb.compl).trans (mul_le_mul_of_nonneg_left hi p.pos.le)

theorem WindowTilt.compact (p : WindowTilt F P s l K g M)
    (cn : 0 ≤ C) (bound : WindowHeightBound F C) : IsCompact (closure (Set.range P)) := by
  apply reverse_history_compact_of_marginals
  intro m δ hp
  have d : 0 < (δ:ℝ) := by exact_mod_cast hp
  have mp := p.pos
  let D := 1 + M*C/δ
  have big : 0 < D := by unfold D; positivity
  have small : M*C/D ≤ δ := by
    apply (div_le_iff₀ big).mpr
    unfold D
    field_simp
    linarith
  have kc := reverse_path_compact (reverseClock s m) big
  refine ⟨_,kc,?_⟩
  filter_upwards [p.outside bound m big kc.isClosed.measurableSet
    (fun i w => reverseWindow_compact F (l i) s (K i) m w)] with i hi
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp (hi.trans small)

theorem WindowTilt.vanish (p : WindowTilt F P s l K g M)
    (bound : WindowHeightBound F C) {μ : ProbabilityMeasure ReverseHistory}
    (weak : Tendsto P atTop (𝓝 μ)) :
    ∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0) := by
  apply reverse_history_vanish_of_price (s:=s) (C:=M*C)
  intro j D dp
  have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ weak
    (reverseAt_continuous j)
  have closed := reverseDecay_closed (reverseClock s j) D
  have obs := p.outside bound j dp closed.measurableSet (fun i w hw t ht =>
    (reverseWindow_low F (l i) s (K i) j w t ht).trans
      (mul_le_mul_of_nonneg_right hw (exp_pos _).le))
  have bd : ENNReal.ofReal (1-M*C/D) ≤
      (μ.map (reverseAt j) : Measure C(ℝ,ℝ)) (reverseDecay (reverseClock s j) D) := by
    by_contra! h
    have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto H closed
    obtain ⟨n,hn,pr⟩ := ((eventually_lt_of_limsup_lt (hh.trans_lt h)).and obs).exists
    rw [measureReal_compl closed.measurableSet,probReal_univ] at pr
    exact hn.not_ge ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (sub_le_comm.mp pr))
  rw [measureReal_compl closed.measurableSet,probReal_univ]
  exact sub_le_comm.mp ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp bd)

#print axioms WindowTilt.compact
#print axioms WindowTilt.vanish
end KiwiLean.R033
