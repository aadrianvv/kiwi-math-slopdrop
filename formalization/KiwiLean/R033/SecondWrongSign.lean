import KiwiLean.R033.WrongSignDrift
import KiwiLean.R033.SechBrownianQuarter
import KiwiLean.R033.StationaryPrice
import KiwiLean.R033.NegativeDegree

/-! The bracket on the persistence rate already makes the wrong-sign
Chebyshev estimate negligible on the two-sign scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem stationary_price_square_growth (G : PathLaw stationary) :
    Tendsto (fun k : ℕ => ((2*k+1:ℕ):ℝ) * stationaryPrice G k ^ 2) atTop atTop := by
  obtain ⟨β,br,rate⟩ := sech_rate_bracket G
  let t (k : ℕ) := log (terminalScale (2*k)) - log 2
  have grow := terminalScale_tendsto.comp
    (tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id)
  have late : Tendsto t atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [(tendsto_log_atTop.comp grow).eventually_ge_atTop (b+log 2)] with k hk
    exact le_sub_iff_add_le.mpr hk
  have large : Tendsto (fun k => exp ((1/4)*t k)) atTop atTop :=
    tendsto_exp_atTop.comp (late.const_mul_atTop (by norm_num))
  apply tendsto_atTop.2
  intro b
  filter_upwards [large.eventually_ge_atTop b,late.eventually (eventually_gt_atTop 0),
    late.eventually (rate.2.eventually_le_const (by linarith [br.2] : β < 3/8))]
    with k hk tp p
  have num : 0 < ((2*k+1:ℕ):ℝ) := by positivity
  have hi : t k ≤ log ((2*k+1:ℕ):ℝ) := by
    unfold t
    rw [← log_div (by unfold terminalScale; positivity) (by norm_num)]
    apply log_le_log (by unfold terminalScale; positivity)
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    unfold terminalScale terminalCut
    exact_mod_cast (show 2*(2*k/4)+2 ≤ (2*k+1)*2 by omega)
  change -log (stationaryPrice G k)/t k ≤ 3/8 at p
  apply hk.trans
  rw [←log_le_log_iff (exp_pos _) (mul_pos num (pow_pos (stationaryPrice_pos G k) _)),
    log_exp,log_mul num.ne' (pow_pos (stationaryPrice_pos G k) _).ne',log_pow]
  push_cast
  push_cast at hi
  linarith only [hi,(div_le_iff₀ tp).mp p]

theorem second_wrong_sign {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (ind : iIndepFun X P)
    (lp : ∀ i, MemLp (X i) 2 P) {m : ℝ} (mp : 0 < m)
    (avg : ∀ i, m ≤ P[X i]) (var : ∀ i, Var[X i; P] ≤ 1) (G : PathLaw stationary) :
    Tendsto (fun k : ℕ => P.real ((fun ω i => X i ω) ⁻¹' negativeDegree (2*k)) /
      stationaryPrice G k ^ 2) atTop (𝓝 0) := by
  have lim : Tendsto (fun k : ℕ =>
      1 / (((2*k+1:ℕ):ℝ) * stationaryPrice G k ^ 2 * m^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((stationary_price_square_growth G).atTop_mul_const (pow_pos mp 2))
  refine squeeze_zero (fun k => div_nonneg measureReal_nonneg (sq_nonneg _)) ?_ lim
  intro k
  have p := wrong_sign_drift X lp (fun _ _ h => ind.indepFun h) mp avg var (2*k+1) (by omega)
  apply (div_le_div_of_nonneg_right ((measureReal_mono ?_).trans p) (sq_nonneg _)).trans
  · rw [div_div]
    exact le_of_eq (by ring)
  exact fun _ h x => (h.2 x).le

#print axioms stationary_price_square_growth
#print axioms second_wrong_sign
end KiwiLean.R033
