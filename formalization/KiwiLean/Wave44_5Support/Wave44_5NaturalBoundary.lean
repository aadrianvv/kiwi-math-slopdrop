module

public import KiwiLean.Wave44_5Support.Wave44_5NoAlgebraicRelation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open scoped Topology
open Filter Set
namespace KiwiLean.Wave44_5

noncomputable def dyadicAngleIndex (θ : ℝ) (j : ℕ) : ℤ :=
  ⌊θ*(2:ℝ)^j/(2*Real.pi)⌋

noncomputable def dyadicAngle (θ : ℝ) (j : ℕ) : ℝ :=
  (dyadicAngleIndex θ j : ℝ)*(2*Real.pi)/(2:ℝ)^j

noncomputable def polarPole (q : ℕ) (θ : ℝ) (j : ℕ) : ℂ :=
  (radialPole q j : ℂ)*Complex.exp ((dyadicAngle θ j : ℂ)*Complex.I)

theorem polarPole_norm (q : ℕ) (hq : 2 ≤ q) (θ : ℝ) (j : ℕ) :
    ‖polarPole q θ j‖ = radialPole q j := by
  rw [polarPole,norm_mul,Complex.norm_real,Real.norm_of_nonneg (radialPole_between q hq j).1.le,
    Complex.norm_exp_ofReal_mul_I,mul_one]

theorem polarPole_exact (q : ℕ) (hq : 2 ≤ q) (θ : ℝ) (j : ℕ) :
    dyadicPole q (polarPole q θ j) := by
  refine ⟨j,?_⟩
  rw [polarPole,mul_pow,← Complex.ofReal_pow,radialPole_power q hq j,← Complex.exp_nat_mul]
  have H : (((2:ℕ)^j : ℕ):ℂ)*((dyadicAngle θ j : ℂ)*Complex.I) =
      (dyadicAngleIndex θ j : ℂ)*(2*Real.pi*Complex.I) := by
    unfold dyadicAngle
    push_cast
    field_simp
  rw [H,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  push_cast
  rfl

theorem dyadicAngle_tendsto (θ : ℝ) : Tendsto (dyadicAngle θ) atTop (𝓝 θ) := by
  have hc : (0:ℝ) < 2*Real.pi := by positivity
  have H (j : ℕ) : θ - (2*Real.pi)/(2:ℝ)^j ≤ dyadicAngle θ j ∧ dyadicAngle θ j ≤ θ := by
    let x := θ*(2:ℝ)^j/(2*Real.pi)
    have hpre := Int.floor_le x
    have hpost := Int.lt_floor_add_one x
    have hpos : (0:ℝ) < (2:ℝ)^j := by positivity
    change (dyadicAngleIndex θ j : ℝ) ≤ θ*(2:ℝ)^j/(2*Real.pi) at hpre
    change θ*(2:ℝ)^j/(2*Real.pi) < (dyadicAngleIndex θ j : ℝ)+1 at hpost
    rw [le_div_iff₀ hc] at hpre
    rw [div_lt_iff₀ hc] at hpost
    unfold dyadicAngle
    constructor
    · apply (le_div_iff₀ hpos).mpr
      rw [sub_mul,div_mul_cancel₀ _ hpos.ne']
      linarith
    · exact (div_le_iff₀ hpos).mpr hpre
  have HP := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have HI := (tendsto_inv_atTop_zero.comp HP).const_mul (2*Real.pi)
  have Hlow : Tendsto (fun j : ℕ => θ - (2*Real.pi)/(2:ℝ)^j) atTop (𝓝 θ) := by
    have := (tendsto_const_nhds (x := θ)).sub HI
    simpa [div_eq_mul_inv] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le Hlow tendsto_const_nhds
    (fun j => (H j).1) (fun j => (H j).2)

theorem radialPole_tendsto (q : ℕ) (hq : 2 ≤ q) : Tendsto (radialPole q) atTop (𝓝 1) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have H := tendsto_inv_atTop_zero.comp hp
  have hqp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have HC : ContinuousAt (fun r : ℝ => ((q:ℝ)⁻¹)^r) (0:ℝ) :=
    Real.continuousAt_const_rpow (by positivity)
  change Tendsto (fun j : ℕ => ((q:ℝ)⁻¹)^((2:ℝ)^j)⁻¹) atTop (𝓝 1)
  simpa only [Function.comp_def,Real.rpow_zero] using HC.tendsto.comp H

theorem polarPole_approaches (q : ℕ) (hq : 2 ≤ q) (a : ℂ) (ha : ‖a‖ = 1) :
    Tendsto (polarPole q (Complex.arg a)) atTop (𝓝[≠] a) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have Hr := (Complex.continuous_ofReal.continuousAt (x := (1:ℝ))).tendsto.comp (radialPole_tendsto q hq)
    have HA := (Complex.continuous_ofReal.continuousAt (x := Complex.arg a)).tendsto.comp
      (dyadicAngle_tendsto (Complex.arg a))
    have HB := (Complex.continuous_exp.continuousAt).tendsto.comp (HA.mul (tendsto_const_nhds (x := Complex.I)))
    have HF := Hr.mul HB
    have he : (1:ℂ)*Complex.exp ((Complex.arg a : ℂ)*Complex.I) = a := by
      simpa only [ha,Complex.ofReal_one] using Complex.norm_mul_exp_arg_mul_I a
    change Tendsto (fun j => (radialPole q j : ℂ)*Complex.exp ((dyadicAngle (Complex.arg a) j : ℂ)*Complex.I)) atTop (𝓝 a)
    simpa only [Function.comp_def,Complex.ofReal_one,he] using HF
  · exact Eventually.of_forall (fun j => by
      change polarPole q (Complex.arg a) j ≠ a
      intro he
      have hh := congrArg norm he
      rw [polarPole_norm q hq,ha] at hh
      exact (radialPole_between q hq j).2.ne hh)

/-- The unit circle is a natural boundary even for meromorphic
continuation, not merely for pointwise holomorphic continuation. -/
theorem natural_boundary (q : ℕ) (hq : 2 ≤ q) (a : ℂ) (ha : ‖a‖ = 1) :
    ¬ ∃ (g : ℂ → ℂ) (r : ℝ), 0 < r ∧
      MeromorphicOn g (Metric.ball a r) ∧
      Set.EqOn g (fullExtension q) (Metric.ball a r ∩ {z | ‖z‖ < 1}) := by
  rintro ⟨g,r,hr,hmer,hagree⟩
  have hm := hmer a (Metric.mem_ball_self hr)
  have H := polarPole_approaches q hq a ha
  have hAnal := H.eventually hm.eventually_analyticAt
  have hBall : ∀ᶠ j in atTop, polarPole q (Complex.arg a) j ∈ Metric.ball a r :=
    (tendsto_nhds_of_tendsto_nhdsWithin H).eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨j,han,hb⟩ := (hAnal.and hBall).exists
  let z := polarPole q (Complex.arg a) j
  have hz : ‖z‖ < 1 := by
    change ‖polarPole q (Complex.arg a) j‖ < 1
    rw [polarPole_norm q hq]
    exact (radialPole_between q hq j).2
  have Hpol := (fullExtension_exact_poles q hq z hz).1.mpr (polarPole_exact q hq _ j)
  have hLoc : g =ᶠ[𝓝 z] fullExtension q := by
    have HU : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
    have HU' := (Metric.isOpen_ball.inter HU).mem_nhds (show z ∈ Metric.ball a r ∩ {z | ‖z‖ < 1} from ⟨hb,hz⟩)
    filter_upwards [HU'] with w hw
    exact hagree hw
  exact Hpol.not_continuousAt (han.congr hLoc).continuousAt

#print axioms natural_boundary
end KiwiLean.Wave44_5
