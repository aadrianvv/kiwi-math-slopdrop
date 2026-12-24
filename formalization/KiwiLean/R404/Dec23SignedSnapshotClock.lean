import KiwiLean.R404.Dec23GPSUniformClock
import KiwiLean.R404.Dec23BiasMeshProbability
/-! An exact two-snapshot calibration of the independent rate field,
using no pivotal clock. At time +1 and -1 its physical product measures
are exactly the natural Stauffer biases, not just comparable clocks. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSMarks
open Set Filter Real MeasureTheory
open scoped ENNReal NNReal Topology

def snapshotGap (R:ℝ):ℝ:=max 0 (min (1/4) (R^(-(3/4:ℝ))))
def snapshotRate (R:ℝ):ℝ:= -Real.log (1-2*snapshotGap R)

theorem snapshotGap_bounds (R:ℝ):0≤snapshotGap R ∧ snapshotGap R≤1/4:=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem snapshotRate_nonneg (R:ℝ):0≤snapshotRate R:=by
  obtain ⟨lo,hi⟩:=snapshotGap_bounds R
  exact neg_nonneg.mpr (Real.log_nonpos (by linarith only [hi]) (by linarith only [lo]))

theorem snapshotRate_le (R:ℝ):snapshotRate R≤4*snapshotGap R:=by
  let g:=snapshotGap R
  have B:=snapshotGap_bounds R
  have floor:(1/2:ℝ)≤1-2*g:=by linarith only [B.2]
  have den:0<1-2*g:=by linarith only [floor]
  change -Real.log (1-2*g)≤4*g
  rw [←Real.log_inv]
  calc Real.log (1-2*g)⁻¹≤(1-2*g)⁻¹-1:=Real.log_le_sub_one_of_pos (inv_pos.mpr den)
       _=2*g/(1-2*g):=by field_simp [den.ne'];ring
       _≤4*g:=by
          apply (div_le_iff₀ den).mpr
          have H:=mul_le_mul_of_nonneg_left floor (show 0≤4*g by nlinarith only [B.1])
          linarith only [H]

theorem snapshot_gap_eventually:∀ᶠ R:ℝ in atTop,snapshotGap R=R^(-(3/4:ℝ)):=by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).eventually (Iio_mem_nhds (by norm_num:(0:ℝ)<1/4))] with R rp small
  rw [snapshotGap,min_eq_right small.le,max_eq_right (Real.rpow_nonneg rp.le _)]

theorem snapshot_rate_bound:∀ᶠ R:ℝ in atTop,snapshotRate R*R^(3/4:ℝ)≤4:=by
  filter_upwards [snapshot_gap_eventually,eventually_gt_atTop (0:ℝ)] with R eq rp
  have H:=mul_le_mul_of_nonneg_right (snapshotRate_le R) (Real.rpow_nonneg rp.le (3/4:ℝ))
  rwa [eq,mul_assoc,←Real.rpow_add rp,neg_add_cancel,Real.rpow_zero,mul_one] at H

theorem snapshot_bias_exact:∀ᶠ R:ℝ in atTop,∀t:ℝ,t=1 ∨ t= -1 →
    biasAt (snapshotRate R) (snapshotRate_nonneg R) t=nearCriticalProbability t R:=by
  filter_upwards [snapshot_gap_eventually,nearCriticalProbability_eventually_eq 1,
    nearCriticalProbability_eventually_eq (-1)] with R eq plus minus t sign
  have B:=snapshotGap_bounds R
  have pos:0<1-2*snapshotGap R:=by linarith only [B.2]
  apply Subtype.ext
  change rawBias (snapshotRate R) t=(nearCriticalProbability t R:ℝ)
  rcases sign with rfl|rfl
  · rw [rawBias,ite_eq_right (by norm_num),mul_one,snapshotRate,neg_neg,Real.exp_log pos,plus,eq]
    ring
  · rw [rawBias,ite_eq_left (by norm_num),mul_neg_one,snapshotRate,neg_neg,Real.exp_log pos,minus,eq]
    ring

theorem physical_snapshots_exact:∀ᶠ R:ℝ in atTop,∀ t:ℝ,t=1 ∨ t= -1 →
    MeasurePreserving (fun m=>process (snapshotRate R) (snapshotRate_nonneg R) m t) markLaw (siteLaw (nearCriticalProbability t R)):=by
  filter_upwards [snapshot_bias_exact] with R states t sign
  change MeasurePreserving (configuration (biasAt (snapshotRate R) (snapshotRate_nonneg R) t)) _ _
  rw [states t sign];exact measurePreserving_configuration _


theorem snapshot_scalar_limit:Tendsto (fun R:ℝ=>snapshotRate R*R^(3/4:ℝ)) atTop (𝓝 2):=by
  have vanish:Tendsto snapshotGap atTop (𝓝 0):=
    (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<3/4)).congr' (snapshot_gap_eventually.mono (fun _ e=>e.symm))
  have top:Tendsto (fun R:ℝ=>2/(1-2*snapshotGap R)) atTop (𝓝 2):=by
    simpa only [Pi.div_def,mul_zero,sub_zero,div_one] using (tendsto_const_nhds:Tendsto (fun _:ℝ=>(2:ℝ)) atTop (𝓝 2)).div (tendsto_const_nhds.sub (vanish.const_mul 2))
      (by norm_num:(1:ℝ)-2*0≠0)
  have interval:∀ᶠ R:ℝ in atTop,2≤snapshotRate R*R^(3/4:ℝ) ∧ snapshotRate R*R^(3/4:ℝ)≤2/(1-2*snapshotGap R):=by
    filter_upwards [snapshot_gap_eventually,eventually_gt_atTop (0:ℝ)] with R eq rp
    let g:=snapshotGap R
    have B:=snapshotGap_bounds R
    have pos:0<1-2*g:=by linarith only [B.2]
    have low:2*g≤snapshotRate R:=by
      have L:=Real.log_le_sub_one_of_pos pos
      change 2*g≤-Real.log (1-2*g)
      linarith only [L]
    have high:snapshotRate R≤2*g/(1-2*g):=by
      change -Real.log (1-2*g)≤_
      rw [←Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr pos)).trans_eq (by field_simp [pos.ne'];ring)
    have eg:g*R^(3/4:ℝ)=1:=by dsimp only [g];rw [eq,←Real.rpow_add rp,neg_add_cancel,Real.rpow_zero]
    have nn:=Real.rpow_nonneg rp.le (3/4:ℝ)
    constructor
    · simpa only [mul_assoc,eg,mul_one] using mul_le_mul_of_nonneg_right low nn
    · calc _≤(2*g/(1-2*g))*R^(3/4:ℝ):=mul_le_mul_of_nonneg_right high nn
           _=2/(1-2*g):=by rw [div_mul_eq_mul_div,mul_assoc,eg,mul_one]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top (interval.mono fun _ h=>h.1) (interval.mono fun _ h=>h.2)

theorem snapshot_activation_exact:∀ᶠ R:ℝ in atTop,1-Real.exp (-(snapshotRate R))=2*R^(-(3/4:ℝ)):=by
  filter_upwards [snapshot_gap_eventually] with R eq
  have pos:0<1-2*snapshotGap R:=by linarith only [(snapshotGap_bounds R).2]
  rw [snapshotRate,neg_neg,Real.exp_log pos,eq]
  ring

#print axioms snapshot_scalar_limit

#print axioms snapshot_rate_bound
#print axioms physical_snapshots_exact
end KiwiLean.R404.Triangular.GPSMarks
