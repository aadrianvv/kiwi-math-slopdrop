import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! A true round-arclength parametrization has unit derivative norm almost
everywhere. Prove this from its variation and Lipschitz bound, rather than
assuming a differentiable parametrization or using a curve-length axiom. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal NNReal Interval Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : ℝ → E} {a b : ℝ} {K : ℝ≥0}

omit [FiniteDimensional ℝ E] in
private lemma ae_lip_bound (h : LipschitzOnWith K v (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), ‖deriv v t‖ ≤ (K:ℝ) := by
  rw [← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
  exact .of_forall fun _ ht ↦ norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) h

private lemma speed_integrable (hab : a≤b) (h : LipschitzOnWith K v (Icc a b)) :
    IntervalIntegrable (fun t ↦ ‖deriv v t‖) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have C : IntegrableOn (fun _ : ℝ ↦ (K:ℝ)) (Ioc a b) := intervalIntegrable_const.1
  apply C.mono' (stronglyMeasurable_deriv v).norm.aestronglyMeasurable
  simpa only [Real.norm_eq_abs,abs_norm] using ae_lip_bound h

/-- Scalar FTC applied to a norming linear functional gives the sharp
vector chord bound with no constant depending on the dimension. -/
theorem chord_le_integral_speed (hab : a≤b) (h : LipschitzOnWith K v (Icc a b)) :
    dist (v b) (v a) ≤ ∫ t in a..b, ‖deriv v t‖ := by
  obtain ⟨L,hL,eqL⟩ := exists_dual_vector'' ℝ (v b-v a)
  have hv := (show LipschitzOnWith K v (uIcc a b) by rwa [uIcc_of_le hab]).absolutelyContinuousOnInterval
  have hc := L.lipschitzWith.comp_absolutelyContinuousOnInterval hv
  have bd : (deriv (L ∘ v)) ≤ᵐ[volume.restrict (Icc a b)] (fun x ↦ ‖deriv v x‖) := by
    rw [Filter.EventuallyLE,← restrict_Ioo_eq_restrict_Icc,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h.ae_differentiableWithinAt_of_mem (μ:=volume)] with x hx hx'
    have hD := ((hx ⟨hx'.1.le,hx'.2.le⟩).differentiableAt (Icc_mem_nhds hx'.1 hx'.2)).hasDerivAt
    rw [(L.hasFDerivAt.comp_hasDerivAt _ hD).deriv]
    calc
      _ ≤ ‖L (deriv v x)‖ := le_abs_self _
      _ ≤ ‖L‖*‖deriv v x‖ := L.le_opNorm _
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (deriv v x))
  change L (v b-v a)=‖v b-v a‖ at eqL
  rw [dist_eq_norm,←eqL,map_sub]
  change (L ∘ v) b-(L ∘ v) a ≤ _
  rw [← hc.integral_deriv_eq_sub]
  exact intervalIntegral.integral_mono_ae_restrict hab hc.intervalIntegrable_deriv (speed_integrable hab h) bd

theorem variation_le_integral_speed (hab : a≤b) (h : LipschitzOnWith K v (Icc a b)) :
    eVariationOn v (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖deriv v t‖) := by
  refine iSup_le fun ⟨n,u,hu,us⟩ ↦ ?_
  have hi := speed_integrable hab h
  have leu (i : ℕ) := hu (Nat.le_succ i)
  have subset (i : ℕ) : Icc (u i) (u (i+1)) ⊆ Icc a b := Icc_subset_Icc (us _).1 (us _).2
  simp_rw [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑i∈Finset.range n, ∫ t in u i..u (i+1),‖deriv v t‖ :=
      Finset.sum_le_sum fun i _ ↦ chord_le_integral_speed (leu i) (h.mono (subset i))
    _ = _ := intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦
      speed_integrable (leu i) (h.mono (subset i))
    _ ≤ _ := intervalIntegral.integral_mono_interval (us _).1 (hu n.zero_le) (us _).2
      (.of_forall fun _ ↦ norm_nonneg _) hi

/-- Exact, non-axiomatic a.e. speed for all constant-rate
parameter intervals, including a zero-rate or zero-length path. -/
theorem speed_of_length (hab : a≤b) (h : LipschitzOnWith K v (Icc a b))
    (hl : eVariationOn v (Icc a b)=ENNReal.ofReal ((K:ℝ)*(b-a))) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), ‖deriv v t‖=(K:ℝ) := by
  have hi := speed_integrable hab h
  have hb : (fun t ↦ ‖deriv v t‖) ≤ᵐ[volume.restrict (Ioc a b)] (fun _ ↦ (K:ℝ)) := ae_lip_bound h
  have A := variation_le_integral_speed hab h
  rw [hl,ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg hab (fun _ _ ↦ norm_nonneg _))] at A
  have t : (∫ _t in a..b,(K:ℝ))=(K:ℝ)*(b-a) := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
  rw [←t,intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab] at A
  have B : IntegrableOn (fun _ : ℝ ↦ (K:ℝ)) (Ioc a b) := intervalIntegrable_const.1
  exact (integral_eq_iff_of_ae_le hi.1 B hb).mp (le_antisymm (integral_mono_ae hi.1 B hb) A)

theorem unit_speed_of_length (hab : a≤b) (h : LipschitzOnWith 1 v (Icc a b))
    (hl : eVariationOn v (Icc a b)=ENNReal.ofReal (b-a)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), ‖deriv v t‖=1 := by
  simpa only [NNReal.coe_one] using speed_of_length hab h (by simpa using hl)
#print axioms chord_le_integral_speed
#print axioms variation_le_integral_speed
#print axioms unit_speed_of_length
end
end KiwiLean.S0002.Arclength
