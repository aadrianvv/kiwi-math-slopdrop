import KiwiLean.P4a.MolchanMax
import KiwiLean.P4a.MolchanMean

/-! The gain of the continuous maximum when adjoining the first unit
interval has an exact mean. No assumption on integer persistence is needed. -/
namespace KiwiLean.P4a.Molchan
open MeasureTheory ProbabilityTheory Set Real
open KiwiLean.P4b
open scoped unitInterval
noncomputable section

variable {h T : ℝ} (F : FBM h)

def rest (T : ℝ) (ω : F.Ω) := top (segment F 1 (T-1) ω) + F.B 1 ω
def gain (T : ℝ) (ω : F.Ω) := top (F.block T ω) - rest F T ω

theorem mean_pos (hh : 0 < h) : 0 < mean F := by
  refine (mean_nonzero F hh).trans_le (integral_mono_ae
    ((integrable_const (0:ℝ)).sup (F.gaussian.hasGaussianLaw_eval 1).integrable)
    (peak_integrable F _) ?_)
  filter_upwards [pinned F hh] with ω hw
  change max 0 (F.B 1 ω) ≤ _
  apply max_le
  · have he := below_top (F.block 1 ω) (0:I)
    change F.B (1*0) ω ≤ _ at he
    rwa [mul_zero,hw] at he
  · have he := below_top (F.block 1 ω) (1:I)
    change F.B (1*1) ω ≤ _ at he
    rwa [one_mul] at he

private theorem shifted_integrable (hh : 0 < h) (hT : 1 ≤ T) :
    Integrable (fun ω ↦ top (segment F 1 (T-1) ω)) F.μ := by
  have ht := sub_nonneg.mpr hT
  have hd : IdentDistrib (segment F 1 (T-1)) (F.block (T-1)) F.μ F.μ :=
    ⟨(segment_meas F _ _).aemeasurable,(F.block_measurable _).aemeasurable,
      (segment_law F hh zero_le_one ht).trans (block_law F hh ht).symm⟩
  exact (hd.comp top_continuous.measurable).integrable_iff.mpr (peak_integrable F _)

theorem gain_integrable (hh : 0 < h) (hT : 1 ≤ T) : Integrable (gain F T) F.μ :=
  (peak_integrable F _).sub ((shifted_integrable F hh hT).add
    (F.gaussian.hasGaussianLaw_eval _).integrable)

theorem gain_mean (hh : 0 < h) (hT : 1 ≤ T) :
    (∫ ω, gain F T ω ∂F.μ) = mean F * (T^h-(T-1)^h) := by
  have hi := shifted_integrable F hh hT
  have hj := (F.gaussian.hasGaussianLaw_eval 1).integrable
  have hk : Integrable (fun ω ↦ top (segment F 1 (T-1) ω) + F.B 1 ω) F.μ := hi.add hj
  unfold gain rest
  rw [integral_sub (peak_integrable F _) hk,integral_add hi hj,
    F.centered,add_zero,peak_mean F hh (zero_le_one.trans hT),
    shift_mean F hh zero_le_one (sub_nonneg.mpr hT),mul_sub]

lemma rest_occurs (hT : 1 ≤ T) (ω : F.Ω) :
    ∃ t ∈ Icc 1 T, F.B t ω = rest F T ω := by
  obtain ⟨z,hz⟩ := occurs (segment F 1 (T-1) ω)
  refine ⟨1+(T-1)*z,⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hT) z.2.1),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hT) z.2.2]⟩,?_⟩
  rw [rest,← hz]
  exact (sub_add_cancel _ _).symm

lemma rest_bound (hT : 1 < T) (ω : F.Ω) {t : ℝ} (ht : t ∈ Icc 1 T) :
    F.B t ω ≤ rest F T ω := by
  have hs := sub_pos.mpr hT
  have h₀ := sub_nonneg.mpr ht.1
  let z : I := ⟨(t-1)/(T-1),div_nonneg h₀ hs.le,(div_le_one hs).mpr (sub_le_sub_right ht.2 1)⟩
  have he : 1+(T-1)*z = t := by
    change 1 + (T-1)*((t-1)/(T-1)) = t
    rw [mul_div_cancel₀ _ hs.ne']
    ring
  refine sub_le_iff_le_add.mp ?_
  have hi := below_top (segment F 1 (T-1) ω) z
  change F.B (1+(T-1)*z) ω - F.B 1 ω ≤ _ at hi
  rwa [he] at hi

lemma gain_nonneg (hT : 1 ≤ T) (ω : F.Ω) : 0 ≤ gain F T ω := by
  obtain ⟨t,ht,he⟩ := rest_occurs F hT ω
  rw [gain,← he]
  have hi := below_top (F.block T ω) (FBM.rescale T t)
  rw [F.block_rescale (zero_lt_one.trans_le hT) (zero_le_one.trans ht.1) ht.2] at hi
  exact sub_nonneg.mpr hi

lemma low_gain (hh : 0 < h) (hT : 1 ≤ T) :
    F.μ.real (low F T) ≤ mean F * (T^h-(T-1)^h) := by
  have hm := low_measurable F hT
  rw [← gain_mean F hh hT,← integral_indicator_one hm]
  refine integral_mono_ae ((integrable_const (1:ℝ)).indicator hm) (gain_integrable F hh hT) ?_
  filter_upwards [pinned F hh] with ω hw
  by_cases he : ω ∈ low F T
  · rw [indicator_of_mem he,Pi.one_apply,gain]
    obtain ⟨t,ht,hu⟩ := rest_occurs F hT ω
    have hz := below_top (F.block T ω) (0:I)
    change F.B (T*0) ω ≤ _ at hz
    rw [mul_zero,hw] at hz
    linarith [he t ht]
  rw [indicator_of_notMem he]
  exact gain_nonneg F hT ω

theorem lower (hh : 0 < h) (T : ℝ) (hT : 1 < T) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    prob F T ^ (1+δ) ≤ exp (16/δ) * (mean F*(T^h-(T-1)^h)) :=
  (low_price F hh hT.le hd hd').trans
    (mul_le_mul_of_nonneg_left (low_gain F hh hT.le) (exp_pos _).le)

#print axioms mean_pos
#print axioms gain_mean
#print axioms lower
end
end KiwiLean.P4a.Molchan
