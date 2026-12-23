import KiwiLean.R404.Dec23OrdinarySiteMean
import KiwiLean.R404.Dec23UnrootedBandMass
import KiwiLean.R404.Dec23TrimmedMassApertures

/-! Continuity-level area thresholds do not worsen the lattice second moment.
Trimmed volumes and the two spatial apertures belong to one ordinary
unrooted observable with a true, not postulated, tight first moment. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology Classical BigOperators

theorem cellAverage_subset_le {a:ℝ} (a0:0≤a) (A:Finset Site) {E F:Set Config} (sub:E⊆F) (ω:Config):
    cellAverage a A E ω ≤ cellAverage a A F ω:=by
  apply mul_le_mul_of_nonneg_left _ (div_nonneg a0 (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro x _
  by_cases hx:ω∈shiftConfig x ⁻¹' E
  · have hy:ω∈shiftConfig x ⁻¹' F:=sub hx
    simp only [Set.indicator_of_mem hx,Set.indicator_of_mem hy,le_refl]
  · simp only [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun _ _=>zero_le_one) _

def trimmedMacroMass (n m t u v:ℕ):Set Config:=
  innerMassBand u v ∩ macroscopicSealedBand n m (3*t)

theorem measurable_trimmedMacroMass (n u v:ℕ) {m t:ℕ} (mp:0<m) (cover:3*t≤m):
    MeasurableSet (trimmedMacroMass n m t u v):=
  (measurable_clusterVolume (Set.to_countable {x:ℕ∞|(u:ℕ∞)≤x ∧ x<(v:ℕ∞)}).measurableSet).inter
    (macroscopic_sealed_band_reads n mp cover).measurableSet

def trimmedAreaLaw (p:Icc (0:ℝ) 1) (center:Site) (n m t u v:ℕ):ProbabilityMeasure ℝ:=
  averageSiteLaw p ((n:ℝ)^(5/91:ℝ)) (reservoirCore center t) (trimmedMacroMass n m t u v)

theorem trimmed_band_of_ordinary_law_at_scales {size:ℕ→ℕ} (inf:Tendsto size atTop atTop) {p:ℕ→Icc (0:ℝ) 1} (center:Site) (m t u v:ℕ→ℕ)
    {K b:ℝ} (K0:0≤K) (bp:0<b)
    (bounds:∀ᶠ n:ℕ in atTop,0<m n ∧ 0<t n ∧ 3*t n≤m n ∧ b*(size n:ℝ)^(1/volumeExponent)≤(t n:ℝ) ∧
        ∀ x:Site,∀ L:ℕ,0<L→L≤3*t n→(siteLaw (p n)).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    {ν:ProbabilityMeasure ℝ} (weak:Tendsto (fun n=>trimmedAreaLaw (p n) center (size n) (m n) (t n) (u n) (v n)) atTop (𝓝 ν)):
    Tendsto (fun n:ℕ=>(size n:ℝ)^(5/91:ℝ)*(siteLaw (p n)).real (trimmedMacroMass (size n) (m n) (t n) (u n) (v n)))
      atTop (𝓝 (∫x:ℝ,max 0 x ∂(ν:Measure ℝ))):=by
  let M:=coreSecondConstant K*(400*b^(-armExponent))^2
  apply mean_of_ordinary_site_law (M:=M) (mul_nonneg (coreSecondConstant_pos K).le (sq_nonneg _)) _ weak
  filter_upwards [bounds,inf.eventually_gt_atTop 0] with n ⟨mp,tp,cover,scale,arm⟩ np
  let z:ℝ:=(size n:ℝ)^(5/91:ℝ)
  let A:=reservoirCore center (t n)
  let S:=macroscopicSealedBand (size n) (m n) (3*t n)
  let T:=trimmedMacroMass (size n) (m n) (t n) (u n) (v n)
  have z0:0≤z:=Real.rpow_nonneg (Nat.cast_nonneg _) _
  have tp':0<A.card:=by dsimp only [A];rw [card_reservoirCore];positivity
  have sm:MeasurableSet S:=(macroscopic_sealed_band_reads (size n) mp cover).measurableSet
  have tm:MeasurableSet T:=measurable_trimmedMacroMass (size n) _ _ mp cover
  refine ⟨z0,tp',tm,?_⟩
  have s (ω:Config):cellAverage z A T ω≤cellAverage z A S ω:=cellAverage_subset_le z0 A inter_subset_right ω
  exact (integral_mono (cellAverage_integrable_sq (p n) z0 A tm) (cellAverage_integrable_sq (p n) z0 A sm)
    (fun ω=>pow_le_pow_left₀ (cellAverage_nonneg z0 A T ω) (s ω) 2)).trans
      (unrooted_band_second_moment_from_arm (p n) center K0 bp np mp tp cover scale arm)

theorem trimmed_band_of_ordinary_law {p:ℕ→Icc (0:ℝ) 1} (center:Site) (m t u v:ℕ→ℕ)
    {K b:ℝ} (K0:0≤K) (bp:0<b)
    (bounds:∀ᶠ n:ℕ in atTop,0<m n ∧ 0<t n ∧ 3*t n≤m n ∧ b*(n:ℝ)^(1/volumeExponent)≤(t n:ℝ) ∧
        ∀ x:Site,∀ L:ℕ,0<L→L≤3*t n→(siteLaw (p n)).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent))
    {ν:ProbabilityMeasure ℝ} (weak:Tendsto (fun n=>trimmedAreaLaw (p n) center n (m n) (t n) (u n) (v n)) atTop (𝓝 ν)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*(siteLaw (p n)).real (trimmedMacroMass n (m n) (t n) (u n) (v n)))
      atTop (𝓝 (∫x:ℝ,max 0 x ∂(ν:Measure ℝ))):=
  trimmed_band_of_ordinary_law_at_scales (size:=id) tendsto_id center m t u v K0 bp bounds weak

#print axioms cellAverage_subset_le
#print axioms trimmed_band_of_ordinary_law
end KiwiLean.R404.Triangular.RecordCross
end
