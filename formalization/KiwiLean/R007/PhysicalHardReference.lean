import KiwiLean.R007.FiniteReferenceSigns
import KiwiLean.R007.PhysicalContinuous
/-! Return the continuum comparison to its original physical cutoff. This is the survival probability for the literal difference of two independent physical white-noise integrals with weight min(1,k/x)/(2√k); the cutoff goes to infinity in the original scale. No assertion about unapproximated Boltzmann arrays is made. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
private theorem up_grid {T : ℝ} (hT : 0≤T) {Y : ℝ → ℝ} (hc : Continuous Y) :
    (∀ q : ℚ, 0 ≤ Y (grid T q)) ↔ ∀ s ∈ Icc 0 T, 0≤Y s := by
  simpa only [neg_nonpos] using grid_test hT (Y:=fun s => -Y s) hc.neg

theorem physical_reference_equivalent {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ (θ C : ℝ) (U : ℝ → ℝ → Ω → ℝ), 0<θ ∧ 0<C ∧
      (∀ T t, Measurable (U T t)) ∧ (∀ T w, Continuous (fun t => U T t w)) ∧
      (∀ T t, (fun w => (J (physicalLoad T t) w-J (whiteMirror (physicalLoad T t)) w)/sqrt 2) =ᵐ[P] U T t) ∧
      let A := fun N : ℝ => {w | ∀ x ∈ Icc 1 N, 0≤U (log N) (log x) w}
      Tendsto (fun N => N^θ*P.real (A N)) atTop (𝓝 C) ∧
      Tendsto (fun N => N^(2*θ)*(P.prod P).real (A N ×ˢ A N)) atTop (𝓝 (C^2)) := by
  choose U hm hc he using physical_continuous_reference law
  obtain ⟨θ,C,V,hθ,hC,_,cv,ev,H,_⟩ := nonnegative_reference_prefactors law
  refine ⟨θ,C,U,hθ,hC,hm,hc,he,?_⟩
  let A := fun N : ℝ => {w | ∀ x ∈ Icc 1 N, 0≤U (log N) (log x) w}
  let K : Set (ℚ → ℝ) := {y | ∀ q, 0≤y q}
  have km : MeasurableSet K := by
    simp only [K,ofPred_forall];exact MeasurableSet.iInter fun q => measurableSet_le measurable_const (measurable_pi_apply q)
  have Ht (T : ℝ) (ht : 0≤T) : P {w | ∀ s ∈ Icc 0 T, 0≤U T s w} = P {w | ∀ s ∈ Icc 0 T, 0≤V T s w} := by
    let X := fun w (q : ℚ) => (J (physicalLoad T (grid T q)) w-J (whiteMirror (physicalLoad T (grid T q))) w)/sqrt 2
    let Y := fun w (q : ℚ) => J (interior T (grid T q)) w
    have Hxy : P (X ⁻¹' K) = P (Y ⁻¹' K) := (physical_difference_joint law law T (grid T)).measure_mem_eq km
    refine (measure_congr (t:=X ⁻¹' K) ?_).trans (Hxy.trans (measure_congr ?_))
    · filter_upwards [ae_all_iff.mpr (fun q : ℚ => he T (grid T q))] with w eq
      apply propext
      exact (up_grid ht (hc T w)).symm.trans (forall_congr' fun i => by rw [←eq i])
    · filter_upwards [ae_all_iff.mpr (fun q : ℚ => ev T (grid T q) (grid_mem ht q))] with w eq
      apply propext
      exact (forall_congr' (p:=fun q => 0≤Y w q) (q:=fun q => 0≤V T (grid T q) w) (fun i => by change (0≤J (interior T (grid T i)) w) ↔ _;rw [eq i])).trans (up_grid ht (cv T w))
  have scale (N : ℝ) (hN : 1≤N) : A N = {w | ∀ t ∈ Icc 0 (log N), 0≤U (log N) t w} := by
    ext w
    constructor
    · intro hw t ht
      have hx : exp t∈Icc 1 N := ⟨one_le_exp ht.1,(exp_le_exp.mpr ht.2).trans_eq (exp_log (zero_lt_one.trans_le hN))⟩
      simpa only [log_exp] using hw (exp t) hx
    · intro hw y hy
      exact hw (log y) ⟨log_nonneg hy.1,log_le_log (zero_lt_one.trans_le hy.1) hy.2⟩
  have lim : Tendsto (fun N : ℝ => N^θ*P.real (A N)) atTop (𝓝 C) := by
    refine (H.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
    rw [Function.comp_apply,scale N hN,measureReal_def,measureReal_def,Ht (log N) (log_nonneg hN),rpow_def_of_pos (zero_lt_one.trans_le hN)]
    rw [mul_comm (log N) θ]
  refine ⟨lim,(lim.pow 2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
  have ep : (N^θ)^2 = N^(2*θ) := by
    rw [←Real.rpow_mul_natCast (zero_lt_one.trans_le hN).le θ 2]
    congr 1
    push_cast
    ring
  rw [mul_pow,ep,measureReal_def,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,pow_two]
#print axioms physical_reference_equivalent
end KiwiLean.R007.Gaussian
