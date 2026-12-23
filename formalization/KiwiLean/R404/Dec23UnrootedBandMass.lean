import KiwiLean.R404.Dec23NonmicroscopicBand
import KiwiLean.R404.TriangularArmCoreBounds

/-! Size-bias is removed by averaging over every site of a finite core.
This is one unrooted macroscopic statistic; different clusters and shared
clusters are both allowed. Its uniformly bounded second moment comes from
the independently checked two-arm sum on the real lattice. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def spatialBandCount (A:Finset Site) (E:Set Config) (ω:Config):ℝ:=
  ∑ x∈A,(shiftConfig x ⁻¹' E).indicator (fun _=>(1:ℝ)) ω

theorem spatialBandCount_nonneg (A:Finset Site) (E:Set Config) (ω:Config):0≤spatialBandCount A E ω:=
  Finset.sum_nonneg fun x _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _

theorem spatialBandCount_le_card (A:Finset Site) (E:Set Config) (ω:Config):spatialBandCount A E ω≤A.card:=by
  calc _ ≤ ∑ _x∈A,(1:ℝ):=by
             apply Finset.sum_le_sum
             intro x _
             by_cases h:ω∈shiftConfig x ⁻¹' E <;> simp [h]
       _ = _:=by simp

theorem measurable_spatialBandCount (A:Finset Site) {E:Set Config} (hE:MeasurableSet E):
    Measurable (spatialBandCount A E):=
  Finset.measurable_sum _ fun x _=>measurable_const.indicator ((measurePreserving_shiftConfig critical x).measurable hE)

theorem spatialBandCount_mean (p:Icc (0:ℝ) 1) (A:Finset Site) {E:Set Config} (hE:MeasurableSet E):
    (∫ω,spatialBandCount A E ω ∂siteLaw p)=(A.card:ℝ)*(siteLaw p).real E:=by
  unfold spatialBandCount
  rw [integral_finsetSum _ (fun x _=>(integrable_const _).indicator ((measurePreserving_shiftConfig p x).measurable hE))]
  calc _ = ∑ _x∈A,(siteLaw p).real E:=by
            apply Finset.sum_congr rfl
            intro x _
            rw [integral_indicator_one ((measurePreserving_shiftConfig p x).measurable hE),
                (measurePreserving_shiftConfig p x).measureReal_preimage hE.nullMeasurableSet]
       _ = _:=by simp

theorem spatialBandCount_dom_arm (A:Finset Site) (n m s:ℕ) (ω:Config):
    spatialBandCount A (macroscopicSealedBand n m s) ω≤(fullPlaneArmCount A s ω:ℝ):=by
  rw [fullPlaneArmCount_cast_eq_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases h:ω∈shiftConfig x ⁻¹' macroscopicSealedBand n m s
  · have H:ω∈fullPlaneArm x s:=by rw [fullPlaneArm_eq_preimage_shift];exact h.2
    simp [h,H]
  · simp only [Set.indicator_of_notMem h]
    exact Set.indicator_nonneg (fun _ _=>zero_le_one) _

private theorem sq_integrable (p:Icc (0:ℝ) 1) (A:Finset Site) (X:Config→ℝ) (hm:Measurable X)
    (lo:∀ω,0≤X ω) (hi:∀ω,X ω≤(A.card:ℝ)):Integrable (fun ω=>X ω^2) (siteLaw p):=by
  apply (integrable_const ((A.card:ℝ)^2)).mono' (hm.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (lo ω) (hi ω) 2

def normalizedBandOccupation (center:Site) (n m t:ℕ) (ω:Config):ℝ:=
  ((n:ℝ)^(5/91:ℝ)/((reservoirCore center t).card:ℝ))*spatialBandCount (reservoirCore center t) (macroscopicSealedBand n m (3*t)) ω

theorem unrooted_band_mean (p:Icc (0:ℝ) 1) (center:Site) (n:ℕ) {m t:ℕ} (mp:0<m) (cover:3*t≤m):
    (∫ω,normalizedBandOccupation center n m t ω ∂siteLaw p)=
      (n:ℝ)^(5/91:ℝ)*(siteLaw p).real (macroscopicSealedBand n m (3*t)):=by
  unfold normalizedBandOccupation
  rw [integral_const_mul,spatialBandCount_mean _ _ (macroscopic_sealed_band_reads n mp cover).measurableSet]
  have pos:0<(reservoirCore center t).card:=by rw [card_reservoirCore];positivity
  field_simp [(Nat.cast_pos.mpr pos:0<((reservoirCore center t).card:ℝ)).ne']

theorem unrooted_band_second_moment_from_arm (p:Icc (0:ℝ) 1) (center:Site) {K:ℝ} (K0:0≤K)
    {b:ℝ} (bp:0<b) {n m t:ℕ} (np:0<n) (mp:0<m) (tp:0<t) (cover:3*t≤m)
    (scale:b*(n:ℝ)^(1/volumeExponent)≤(t:ℝ))
    (arms:∀x:Site,∀L:ℕ,0<L→L≤3*t→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent)):
    (∫ω,(normalizedBandOccupation center n m t ω)^2 ∂siteLaw p)≤
      coreSecondConstant K*(400*b^(-armExponent))^2:=by
  let A:=reservoirCore center t
  let E:=macroscopicSealedBand n m (3*t)
  let c:ℝ:=(n:ℝ)^(5/91:ℝ)/(A.card:ℝ)
  let X:=spatialBandCount A E
  let Y:=fun ω=>(fullPlaneArmCount A (3*t) ω:ℝ)
  have eme:MeasurableSet E:=(macroscopic_sealed_band_reads n mp cover).measurableSet
  have grow (ω):X ω≤Y ω:=spatialBandCount_dom_arm A n m (3*t) ω
  have IX:=sq_integrable p A X (measurable_spatialBandCount A eme) (spatialBandCount_nonneg A E) (spatialBandCount_le_card A E)
  have IY:=sq_integrable p A Y (measurable_fullPlaneArmCount_real A (3*t)) (fun _=>Nat.cast_nonneg _)
     (fun ω=>by dsimp only [Y,fullPlaneArmCount];exact_mod_cast Finset.card_filter_le _ _)
  have comp: (∫ω,X ω^2 ∂siteLaw p)≤coreSecondConstant K*((t:ℝ)^volumeExponent)^2:=
    (integral_mono IX IY (fun ω=>pow_le_pow_left₀ (spatialBandCount_nonneg A E ω) (grow ω) 2)).trans
      (integral_reservoirCore_armCount_sq_upper p center tp K0 arms)
  have tpos:0<(t:ℝ):=Nat.cast_pos.mpr tp
  have Ac:0<(A.card:ℝ):=by dsimp only [A];rw [card_reservoirCore];positivity
  have c0:0≤c:=div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) Ac.le
  let R:=(n:ℝ)^(1/volumeExponent)
  have Rp:0<R:=Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _
  have exp:R^armExponent=(n:ℝ)^(5/91:ℝ):=by
    dsimp only [R];rw [←Real.rpow_mul (Nat.cast_nonneg _)];norm_num [volumeExponent,armExponent]
  have tsq:(t:ℝ)^2≤400*(A.card:ℝ):=by
    have H:=reservoirCore_card_lower center t
    change (t:ℝ)^2≤400*((reservoirCore center t).card:ℝ)
    linarith only [H]
  have cancel:(R^armExponent)*(t:ℝ)^(-armExponent)≤b^(-armExponent):=by
    calc _ ≤ R^armExponent*(b*R)^(-armExponent):=mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (mul_pos bp Rp) scale (by norm_num [armExponent])) (Real.rpow_nonneg Rp.le _)
         _ = _:=by rw [Real.mul_rpow bp.le Rp.le,Real.rpow_neg Rp.le];field_simp [(Real.rpow_pos_of_pos Rp _).ne']
  have rate:c*(t:ℝ)^volumeExponent≤400*b^(-armExponent):=by
    have re:(t:ℝ)^volumeExponent=(t:ℝ)^2*(t:ℝ)^(-armExponent):=by
      rw [←Real.rpow_two,←Real.rpow_add tpos];norm_num [volumeExponent,armExponent]
    change (n:ℝ)^(5/91:ℝ)/(A.card:ℝ)*(t:ℝ)^volumeExponent≤_
    rw [←exp,re]
    calc _ ≤ R^armExponent/(A.card:ℝ)*(400*(A.card:ℝ)*(t:ℝ)^(-armExponent)):=mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right tsq (Real.rpow_nonneg tpos.le _)) (by positivity)
         _ = 400*(R^armExponent*(t:ℝ)^(-armExponent)):=by field_simp [Ac.ne']
         _ ≤ _:=mul_le_mul_of_nonneg_left cancel (by norm_num)
  change (∫ω,(c*X ω)^2 ∂siteLaw p)≤_
  simp_rw [mul_pow]
  rw [integral_const_mul]
  calc _ ≤ c^2*(coreSecondConstant K*((t:ℝ)^volumeExponent)^2):=mul_le_mul_of_nonneg_left comp (sq_nonneg _)
       _ = coreSecondConstant K*(c*(t:ℝ)^volumeExponent)^2:=by ring
       _ ≤ _:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg c0 (Real.rpow_nonneg tpos.le _)) rate 2) (coreSecondConstant_pos K).le

#print axioms spatialBandCount_mean
#print axioms unrooted_band_mean
#print axioms unrooted_band_second_moment_from_arm
end KiwiLean.R404.Triangular.RecordCross
end
