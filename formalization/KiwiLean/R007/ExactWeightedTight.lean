import KiwiLean.R007.ExactReflectedBox
import KiwiLean.R007.ExactTightUpgrade

/-! Compact containment after exponential damping of the negative slope. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature Gaussian BlockApprox
open scoped ENNReal NNReal Topology

theorem weighted_truncated_tail {θ D : ℝ} (dp : 0 < D) (stat : StationaryPrefactor θ D)
    {R ε : ℝ} (rn : 0 ≤ R) (ep : 0 < ε) :
    ∃ K : Set LowTriple, IsCompact K ∧ ∀ᶠ n in atTop,
      (weightedQuarterLaw θ n).toMeasure ({z | -R ≤ z.1} ∩ Kᶜ) ≤ ENNReal.ofReal ε := by
  obtain ⟨X,xp,tail⟩ := stationary_raw_tails dp stat rn ep
  let K := tripleBox (16*(R+5*X))
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine ⟨K,hk,?_⟩
  obtain ⟨heat,large,small⟩ := quarter_split_asymptotic temperature temperature_pos temperature_large
  filter_upwards [tail,large.eventually_gt_atTop 0,small,
    heat.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/8 < 1/4))] with n hn hm high low
  let M := temperature n
  let m := quarterSide M
  let μ := pairLaw (originalTilt n) m
  have mp := temperature_pos n
  have lo : M/8 ≤ m := by
    change 1/8 < (m:ℝ)/M at low
    rw [lt_div_iff₀ mp] at low
    linarith
  have hi : (m:ℝ) ≤ M := by dsimp [m,M]; linarith
  let E : Set LowTriple := {z | -R ≤ z.1} ∩ Kᶜ
  have me : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_fst).inter hk.measurableSet.compl
  rw [quarter_weighted_apply θ n me]
  have dom : (∫⁻ x in quarterTriple n ⁻¹' E, ENNReal.ofReal (slopeDamping (quarterTriple n x).1)
      ∂quarterBase θ n) ≤ quarterBase θ n (quarterTriple n ⁻¹' E) := by
    apply (lintegral_mono (g:=fun _ => (1:ℝ≥0∞)) (fun x =>
      ENNReal.ofReal_le_one.mpr (slopeDamping_le_one _))).trans
    simp
  apply dom.trans
  change ENNReal.ofReal (M^θ) * μ (quarterTriple n ⁻¹' E) ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),← ENNReal.ofReal_mul (rpow_nonneg mp.le _)]
  apply ENNReal.ofReal_le_ofReal
  change M^θ * μ.real (quarterTriple n ⁻¹' E) ≤ _
  have swap : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
  rw [← global_packet_event swap _ MeasurableSet.of_discrete]
  apply le_trans _ hn
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg mp.le _)
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro v hv
  change quarterTriple n v.swap ∈ E at hv
  rw [quarterTriple,dite_eq_left hm] at hv
  refine ⟨(slope_reflection hm mp _ v).mp hv.1, ?_⟩
  simp only [Set.mem_ofPred_eq]
  by_contra! h
  exact hv.2 (reflected_triple_box hm mp lo hi rn xp v hv.1 h.1 h.2)

theorem weighted_quarter_control {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) :
    ∃ (C : ℝ≥0) (u : ℕ → ℝ≥0) (K : ℕ → Set LowTriple), Tendsto u atTop (𝓝 0) ∧
      (∀ i, IsCompact (K i)) ∧ ∀ᶠ n in atTop, (weightedQuarterLaw θ n).mass ≤ C ∧
        ∀ i, weightedQuarterLaw θ n (K i)ᶜ ≤ u i := by
  obtain ⟨B,fin,cap⟩ := weighted_slope_cap tp dp stat
  have tight : ∀ ε : ℝ, 0 < ε → ∃ K : Set LowTriple, IsCompact K ∧
      ∀ᶠ n in atTop, (weightedQuarterLaw θ n).toMeasure Kᶜ ≤ ENNReal.ofReal ε := by
    intro ε ep
    have decay := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B.toReal
    rw [zero_mul] at decay
    obtain ⟨y,hy,yp⟩ := ((decay.eventually (gt_mem_nhds (half_pos ep))).and
      (eventually_ge_atTop (0:ℝ))).exists
    let R := 64*y
    have small : ENNReal.ofReal (exp (-R/64)) * B ≤ ENNReal.ofReal (ε/2) := by
      rw [show -R/64 = -y by unfold R; ring, ← ENNReal.ofReal_toReal fin,
        ← ENNReal.ofReal_mul (exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal hy.le
    obtain ⟨K,hk,tail⟩ := weighted_truncated_tail dp stat (show 0 ≤ R by unfold R; positivity)
      (half_pos ep)
    refine ⟨K,hk,?_⟩
    filter_upwards [tail,cap] with n hn bound
    let A : Set LowTriple := {z | z.1 < -R}
    have neg := bound R A (measurableSet_lt measurable_fst measurable_const)
      (fun z hz => (min_le_right 0 z.1).trans (le_of_lt hz))
    have cover : Kᶜ ⊆ A ∪ ({z | -R ≤ z.1} ∩ Kᶜ) := by
      intro z hz
      exact (lt_or_ge z.1 (-R)).imp_right fun h => ⟨h,hz⟩
    apply ((measure_mono cover).trans (measure_union_le ..)).trans
    apply (add_le_add (neg.trans small) hn).trans
    rw [← ENNReal.ofReal_add (half_pos ep).le (half_pos ep).le, add_halves]
  obtain ⟨u,K,hu,hk,b⟩ := upgrade_quarter_tightness tight
  refine ⟨B.toNNReal,u,K,hu,hk,?_⟩
  filter_upwards [cap] with n bound
  refine ⟨?_, b n⟩
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_toNNReal fin]
  have h := bound 0 univ MeasurableSet.univ (fun z _ => by simp)
  simpa using h

#print axioms weighted_quarter_control
end KiwiLean.R007.BlockFourier.MacroBridge
