import KiwiLean.P4a.MolchanScaling
import KiwiLean.P4a.MolchanContinuum

/-! Compact-path maxima, exact scaling of their distribution and mean. -/
namespace KiwiLean.P4a.Molchan
open MeasureTheory ProbabilityTheory Set Real
open KiwiLean.P4b
open scoped unitInterval
noncomputable section

def top (f : C(I, ℝ)) : ℝ := sSup (Set.range f)

lemma occurs (f : C(I, ℝ)) : ∃ t, f t = top f :=
  (isCompact_range f.continuous).sSup_mem (range_nonempty f)

lemma below_top (f : C(I, ℝ)) (z : I) : f z ≤ top f :=
  le_csSup (isCompact_range f.continuous).bddAbove (mem_range_self _)

lemma top_le {f : C(I, ℝ)} {b : ℝ} (h : ∀ t, f t ≤ b) : top f ≤ b := by
  obtain ⟨z,hz⟩ := occurs f
  exact hz.symm.trans_le (h z)

lemma top_continuous : Continuous top := by
  have he (f g : C(I, ℝ)) : top f - top g ≤ dist f g := by
    obtain ⟨z,hz⟩ := occurs f
    have hu : dist (f z) (g z) ≤ dist f g := ContinuousMap.dist_apply_le_dist z
    rw [Real.dist_eq,hz] at hu
    exact (sub_le_sub_left (below_top g z) _).trans ((le_abs_self _).trans hu)
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro f g
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  exact ⟨by linarith [he g f,dist_comm f g],he f g⟩

lemma top_smul (f : C(I, ℝ)) {c : ℝ} (hc : 0 ≤ c) :
    top (c • f) = c * top f := by
  apply le_antisymm (top_le (fun z ↦ mul_le_mul_of_nonneg_left (below_top f z) hc))
  obtain ⟨z,hz⟩ := occurs f
  rw [← hz]
  exact below_top (c • f) z

variable {h a T : ℝ} (F : FBM h)

def mean := ∫ ω, top (F.block 1 ω) ∂F.μ

lemma peak_integrable (T : ℝ) : Integrable (fun ω ↦ top (F.block T ω)) F.μ := by
  refine (F.block_law T).integrable.norm.mono'
    (top_continuous.measurable.comp (F.block_measurable T)).aestronglyMeasurable ?_
  exact ae_of_all _ fun ω ↦ by
    obtain ⟨z,hz⟩ := occurs (F.block T ω)
    rw [← hz]
    exact (F.block T ω).norm_coe_le_norm z

private lemma scaled_meas (T : ℝ) : Measurable (fun ω ↦ T^h • F.block 1 ω) :=
  (measurable_const (a := T^h)).smul (F.block_measurable _)

private lemma top_mean {G : F.Ω → C(I, ℝ)} (hG : Measurable G) (hT : 0 ≤ T)
    (he : F.μ.map G = F.μ.map (fun ω ↦ T^h • F.block 1 ω)) :
    ∫ ω, top (G ω) ∂F.μ = mean F * T^h := by
  rw [← integral_map hG.aemeasurable top_continuous.measurable.aestronglyMeasurable, he,
      integral_map (scaled_meas F T).aemeasurable top_continuous.measurable.aestronglyMeasurable]
  simp_rw [top_smul _ (rpow_nonneg hT h)]
  rw [integral_const_mul,mul_comm]
  rfl

theorem peak_mean (hh : 0 < h) (hT : 0 ≤ T) :
    ∫ ω, top (F.block T ω) ∂F.μ = mean F * T^h :=
  top_mean F (F.block_measurable _) hT (block_law F hh hT)

theorem shift_mean (hh : 0 < h) (ha : 0 ≤ a) (hT : 0 ≤ T) :
    ∫ ω, top (segment F a T ω) ∂F.μ = mean F * T^h :=
  top_mean F (segment_meas F _ _) hT (segment_law F hh ha hT)

def small (T L : ℝ) := {ω | top (F.block T ω) ≤ L}

lemma small_meas (T L : ℝ) : MeasurableSet (small F T L) :=
  measurableSet_le (top_continuous.measurable.comp (F.block_measurable T)) measurable_const

theorem at_one (hT : 0 < T) : F.μ.real (small F T 1) = prob F T := by
  unfold prob levelOne
  apply congrArg F.μ.real
  ext ω
  constructor
  · intro hω t ht
    have hu := (below_top (F.block T ω) (FBM.rescale T t)).trans hω
    rwa [F.block_rescale hT ht.1 ht.2] at hu
  intro hω
  exact top_le fun z ↦ hω (T*z) ⟨mul_nonneg hT.le z.2.1,mul_le_of_le_one_right hT.le z.2.2⟩

private lemma small_scaled (hh : 0 < h) (hT : 0 < T) (L : ℝ) :
    F.μ.real (small F T L) = F.μ.real {ω | T^h * top (F.block 1 ω) ≤ L} := by
  have hm : MeasurableSet {f | top f ≤ L} :=
    measurableSet_le top_continuous.measurable measurable_const
  change F.μ.real (F.block T ⁻¹' {f | top f ≤ L}) = _
  rw [← map_measureReal_apply (F.block_measurable T) hm,block_law F hh hT.le,
    map_measureReal_apply (scaled_meas F T) hm]
  simp only [preimage_ofPred_eq, top_smul _ (rpow_nonneg hT.le h)]

theorem small_law (hh : 0 < h) (hT : 0 < T) {L : ℝ} (hl : 0 < L) :
    F.μ.real (small F T L) = prob F (T/L^(1/h)) := by
  rw [← at_one F (by positivity),small_scaled F hh hT,small_scaled F hh (by positivity),
    Real.div_rpow hT.le (by positivity),← Real.rpow_mul hl.le,one_div,
    inv_mul_cancel₀ hh.ne',rpow_one]
  apply congrArg F.μ.real
  ext ω
  simp only [mem_ofPred,div_mul_eq_mul_div,div_le_iff₀ hl,one_mul]

#print axioms peak_mean
#print axioms shift_mean
#print axioms small_law
end
end KiwiLean.P4a.Molchan
