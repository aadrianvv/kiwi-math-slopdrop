import KiwiLean.R405.ConeDensityLocal
import KiwiLean.R405.FlatConeLocalBounds
import KiwiLean.R405.FlatConeChartGlue
import KiwiLean.R405.RealInversionMass

/-! # The real oval has finite, strictly positive genuine flat length
No unmarked choice of infinity and no global Euclidean length hypothesis is
made: each cone exponent is integrable in its own chart, and an exact
reciprocal change of variable controls both infinite tails at once. -/
namespace KiwiLean.R405.FlatDifferential
open Set Filter Function Topology Polynomial MeasureTheory
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

def realDensity (N:ℕ) (D:ℂ[X]) (x:ℝ):ℝ:=unitDensity N D (x:ℂ)

theorem realDensity_nonneg (N:ℕ) (D:ℂ[X]) (x:ℝ):0≤realDensity N D x:=
  one_div_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _)

theorem measurable_realDensity (N:ℕ) (D:ℂ[X]):Measurable (realDensity N D):=by
  unfold realDensity unitDensity
  have hc:Continuous (fun x:ℝ=>D.eval (x:ℂ)):=D.continuous.comp Complex.continuous_ofReal
  exact measurable_const.div (hc.norm.measurable.pow_const _)

theorem finite_real_cone_interval (N a:ℕ) (D A:ℂ[X]) (c:ℝ)
    (eq:D=(X-C (c:ℂ))^a*A) (nz:A.eval (c:ℂ)≠0)
    (ex:-1< - ((a:ℝ)*(N:ℝ)⁻¹)):
    ∃e:ℝ,0<e ∧ IntegrableOn (realDensity N D) (Icc (c-e) (c+e)):=by
  obtain ⟨_,L,_,_,bound⟩:=local_cone_prices N a D A (c:ℂ) eq nz
  have B:∀ᶠx in 𝓝 c,realDensity N D x≤L*|x-c|^(-((a:ℝ)*(N:ℝ)⁻¹)):=by
    filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually bound] with x hx
    simpa only [realDensity,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hx.2
  obtain ⟨r,rp,Br⟩:=Metric.eventually_nhds_iff.mp B
  have lr:c-r/2≤c+r/2:=by linarith
  have H:IntegrableOn (fun t:ℝ=>L*|t-c|^(-((a:ℝ)*(N:ℝ)⁻¹))) (Icc (c-r/2) (c+r/2)):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le lr).mp ((cone_power_integrable ex).const_mul L)
  refine ⟨r/2,by positivity,Integrable.mono' H (measurable_realDensity N D).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (realDensity_nonneg N D x)]
  apply Br
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem actual_real_cone_mass (u:S→ℕ) (fin:(marks u).Finite)
    (pos:∀z,0<u z) (flatChi:orbChi u fin=0):
    let T:=fin.toFinset
    let N:=∏w∈T,u w
    let D:=word T (debit N u) factor
    Integrable (realDensity N D) ∧ 0<∫x,realDensity N D x:=by
  classical
  let T:=fin.toFinset
  let N:=∏w∈T,u w
  let D:=word T (debit N u) factor
  let E:=word T (debit N u) inverseFactor
  change Integrable (realDensity N D) ∧ _
  have off (w:S) (notmem:w∉T):u w=1:=by
    by_contra ne
    exact notmem (fin.mem_toFinset.mpr ne)
  have ao (w:S) (hw:w∉T):debit N u w=0:=by simp [debit,off w hw]
  obtain ⟨pn,dv⟩:=common_weight_scale u T pos off
  have loc (c:ℝ):∃e:ℝ,0<e ∧ IntegrableOn (realDensity N D) (Icc (c-e) (c+e)):=by
    obtain ⟨A,eq,nonzero⟩:=finite_chart_cone_factor T (debit N u) ao (c:ℂ)
    exact finite_real_cone_interval _ _ _ A c eq nonzero (physical_cone_exponent N pn u pos dv _).1
  have finiteChart (a b:ℝ):IntegrableOn (realDensity N D) (Icc a b):=by
    apply LocallyIntegrableOn.integrableOn_isCompact _ isCompact_Icc
    intro c _
    obtain ⟨e,ep,h⟩:=loc c
    exact ⟨Icc (c-e) (c+e),mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),h⟩
  have inverseOrigin:∃e:ℝ,0<e ∧ IntegrableOn (realDensity N E) (Icc (-e) e):=by
    obtain ⟨A,eq,nz⟩:=reciprocal_chart_cone_factor T (debit N u) ao
    have e:E=(X-C ((0:ℝ):ℂ))^(debit N u ∞)*A:=by simpa only [Complex.ofReal_zero,map_zero,sub_zero] using eq
    simpa only [zero_sub,zero_add] using finite_real_cone_interval N _ E A 0 e nz (physical_cone_exponent N pn u pos dv ∞).1
  have chart (x:ℝ) (nz:x≠0):|x|⁻¹^2*realDensity N D x⁻¹=realDensity N E x:=by
    simpa only [realDensity,Complex.ofReal_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow]
      using (intrinsic_flat_chart u fin pos flatChi (x:ℂ) (Complex.ofReal_ne_zero.mpr nz)).symm
  have hi:=integrable_from_reciprocal finiteChart inverseOrigin chart
  refine ⟨hi,(integral_pos_iff_support_of_nonneg (realDensity_nonneg N D) hi).mpr ?_⟩
  have dn:D≠0:=word_nonzero factor_nonzero
  have finiteZeros:{x:ℝ|D.eval (x:ℂ)=0}.Finite:=(finite_setOfPred_isRoot dn).preimage Complex.ofReal_injective.injOn
  have eq:Function.support (realDensity N D)=ᵐ[volume] univ:=by
    filter_upwards [finiteZeros.countable.ae_notMem volume] with x hx
    have h:D.eval (x:ℂ)≠0:=hx
    have p:0<realDensity N D x:=one_div_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _)
    exact propext (iff_true_intro p.ne')
  rw [measure_congr eq]
  rw [Real.volume_univ]
  exact ENNReal.zero_lt_top

#print axioms finite_real_cone_interval
#print axioms actual_real_cone_mass
end
end KiwiLean.R405.FlatDifferential
