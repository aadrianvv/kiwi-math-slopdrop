import KiwiLean.S0006.Coordinates
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Elementary n-dimensional unit-ball volume upper bound obtained by
slicing along one coordinate and a Gaussian envelope. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma ball_split_preimage :
  (toLp 2 : ℝ × F → WithLp 2 (ℝ × F)) ⁻¹' closedBall 0 1 =
    {p : ℝ × F | p.1^2+‖p.2‖^2≤1} := by
  ext p
  rw [mem_preimage,mem_closedBall,dist_zero_right]
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 p)
  change ‖toLp 2 p‖^2=‖p.1‖^2+‖p.2‖^2 at hsq
  rw [Real.norm_eq_abs,sq_abs] at hsq
  change ‖toLp 2 p‖≤1 ↔ _
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,hsq,one_pow]
  rfl

theorem unitBall_split_volume_bound (hd : 0<Module.finrank ℝ F) :
    (volume : Measure (WithLp 2 (ℝ × F))).real (closedBall 0 1) ≤
      Real.sqrt (2*Real.pi/(Module.finrank ℝ F:ℝ))*(volume : Measure F).real (closedBall 0 1) := by
  let d := Module.finrank ℝ F
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  let B : Set (ℝ × F) := {p | p.1^2+‖p.2‖^2≤1}
  have hB : MeasurableSet B := (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)) continuous_const).measurableSet
  have hv := (WithLp.volume_preserving_toLp ℝ F).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × F)).measurableEmbedding (closedBall (0:WithLp 2 (ℝ × F)) 1)
  rw [ball_split_preimage] at hv
  change volume B = _ at hv
  let V := (volume : Measure F) (closedBall 0 1)
  have hVfin : V≠⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hslice : ∀ z : ℝ, (volume : Measure F) (Prod.mk z ⁻¹' B) ≤
      ENNReal.ofReal (Real.exp (-(d:ℝ)/2*z^2))*V := by
    intro z
    by_cases hz : z^2≤1
    · let r := Real.sqrt (1-z^2)
      have hr : 0≤r := Real.sqrt_nonneg _
      have hr2 : r^2=1-z^2 := Real.sq_sqrt (sub_nonneg.mpr hz)
      have hset : Prod.mk z ⁻¹' B = closedBall (0:F) r := by
        ext y
        change z^2+‖y‖^2≤1 ↔ _
        rw [mem_closedBall,dist_zero_right,←sq_le_sq₀ (norm_nonneg _) hr,hr2]
        constructor <;> intro hh <;> linarith
      have hex : r ≤ Real.exp (-z^2/2) := by
        apply (sq_le_sq₀ hr (Real.exp_pos _).le).mp
        rw [hr2]
        have he : Real.exp (-z^2/2)^2 = Real.exp (-(z^2)) := by
          rw [pow_two, ←Real.exp_add]
          congr 1
          ring
        rw [he]
        exact Real.one_sub_le_exp_neg _
      have hpow := pow_le_pow_left₀ hr hex d
      have hpow' : r^d≤Real.exp (-(d:ℝ)/2*z^2) := by
        rw [←Real.exp_nat_mul] at hpow
        convert hpow using 1
        congr 1
        ring
      rw [hset,addHaar_closedBall' _ _ hr]
      gcongr
    · have hset : Prod.mk z ⁻¹' B = (∅:Set F) := by
        ext y
        simp only [mem_preimage,Set.mem_empty_iff_false,iff_false]
        intro hy
        change z^2+‖y‖^2≤1 at hy
        exact hz (hy.trans' (by nlinarith [sq_nonneg ‖y‖] : z^2≤z^2+‖y‖^2))
      rw [hset,measure_empty]
      exact bot_le
  have hGint : Integrable (fun z : ℝ => Real.exp (-(d:ℝ)/2*z^2)) volume := by
    convert integrable_exp_neg_mul_sq (show 0<(d:ℝ)/2 by positivity) using 1
    funext z
    congr 1
    ring
  have hG : ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(d:ℝ)/2*z^2)) ∂volume =
      ENNReal.ofReal (Real.sqrt (2*Real.pi/(d:ℝ))) := by
    rw [←ofReal_integral_eq_lintegral_ofReal hGint (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
    congr 1
    have hh := integral_gaussian ((d:ℝ)/2)
    have he : (fun z : ℝ => Real.exp (-(d:ℝ)/2*z^2)) = (fun z : ℝ => Real.exp (-((d:ℝ)/2)*z^2)) := by
      funext z; congr 1; ring
    rw [he, hh]
    congr 1
    ring
  have hupper : (volume : Measure (ℝ × F)) B ≤ ENNReal.ofReal (Real.sqrt (2*Real.pi/(d:ℝ)))*V := by
    change ((volume : Measure ℝ).prod (volume : Measure F)) B ≤ _
    rw [Measure.prod_apply hB]
    calc
      _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(d:ℝ)/2*z^2))*V ∂volume := lintegral_mono hslice
      _ = _ := by
        rw [lintegral_mul_const _ (by fun_prop),hG]
  change ((volume : Measure (WithLp 2 (ℝ × F))) (closedBall 0 1)).toReal ≤ _
  rw [←hv]
  have hfin : ENNReal.ofReal (Real.sqrt (2*Real.pi/(d:ℝ)))*V≠⊤ := by finiteness
  have hh := ENNReal.toReal_mono hfin hupper
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hh
  exact hh

end KiwiLean.S0006
