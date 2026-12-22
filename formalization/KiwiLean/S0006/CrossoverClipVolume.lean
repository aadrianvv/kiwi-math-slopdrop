import KiwiLean.S0006.CrossoverClip
import Mathlib.Analysis.Complex.Exponential

/-! Quantitative upper volume estimate for filling the central waist.
The power bound is uniform as the critical parameter tends to zero. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal symmDiff

lemma crossMaxSq_gap (α : ℝ) (ha : 1/2<α) (ha1 : α≤3/5) :
    1≤crossMaxSq α ∧ crossMaxSq α≤1+2*(2*α-1)^2 := by
  let p:=2*α-1
  have hp : 0<p := by dsimp [p]; linarith
  have hp' : p≤1/5 := by dsimp [p]; linarith
  have hα : 0<α := by linarith
  have hα' : α<1 := by linarith
  have hB : 0<1-p^2 := by nlinarith [pow_le_pow_left₀ hp.le hp' 2]
  have heq : 4*α*(1-α)=1-p^2 := by dsimp [p]; ring
  change 1≤1/(4*α*(1-α)) ∧ 1/(4*α*(1-α))≤1+2*p^2
  rw [heq]
  constructor
  · rw [le_div_iff₀ hB]; nlinarith [sq_nonneg p]
  · apply (div_le_iff₀ hB).mpr
    nlinarith [mul_nonneg (sq_nonneg p) (show 0≤1-2*p^2 by nlinarith [pow_le_pow_left₀ hp.le hp' 2])]

lemma crossWaistEdge_bound (α : ℝ) (ha : 1/2<α) (ha1 : α≤3/5) :
    crossWaistEdge α≤2*Real.sqrt (2*α-1) := by
  have hα : 0<α := by linarith
  have hB : 0<1-α := by linarith
  have hP : 0<2*α-1 := by linarith
  have hDen : 1/4≤4*α*(1-α)^2 := by
    have hh := pow_le_pow_left₀ (show (0:ℝ)≤2/5 by norm_num) (show 2/5≤1-α by linarith) 2
    have hh' := mul_le_mul_of_nonneg_right (show (2:ℝ)≤4*α by linarith) (sq_nonneg (1-α))
    nlinarith
  unfold crossWaistEdge
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hP.le]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hDen hP.le]

lemma crossClip_shell_power (α : ℝ) (ha : 1/2<α) (ha1 : α≤3/5) (d : ℕ)
    (hp : (d:ℝ)*(2*α-1)^2≤4) :
    (Real.sqrt (crossMaxSq α))^d-1≤2*(d:ℝ)*(2*α-1)^2*Real.exp 8 := by
  let p:=2*α-1
  let r:=Real.sqrt (crossMaxSq α)
  have hp0 : 0<p := by dsimp [p]; linarith
  obtain ⟨hb,hb'⟩ := crossMaxSq_gap α ha ha1
  have hr1 : 1≤r := by simpa [r] using Real.sqrt_le_sqrt hb
  have hr : r≤1+2*p^2 := (Real.sqrt_le_self_iff.mpr (Or.inr hb)).trans hb'
  have hex : r≤Real.exp (2*p^2) := hr.trans (by simpa only [add_comm] using Real.add_one_le_exp (2*p^2))
  have hpow : r^d≤Real.exp 8 := by
    have hh := pow_le_pow_left₀ (zero_le_one.trans hr1) hex d
    rw [←Real.exp_nat_mul] at hh
    exact hh.trans (Real.exp_le_exp.mpr (by nlinarith : (d:ℝ)*(2*p^2)≤8))
  have hgap := abs_pow_sub_pow_le (a:=r) (b:=1) (n:=d)
  have hpow1 : 1≤r^d := one_le_pow₀ hr1
  rw [one_pow,abs_of_nonneg (sub_nonneg.mpr hpow1),abs_of_nonneg (sub_nonneg.mpr hr1),
    abs_of_nonneg (zero_le_one.trans hr1),abs_one,max_eq_left hr1] at hgap
  have hpow' : r^(d-1)≤Real.exp 8 := (pow_right_mono₀ hr1 (by omega : d-1≤d)).trans hpow
  have hstep : (r-1)*(d:ℝ)*r^(d-1)≤(2*p^2)*(d:ℝ)*Real.exp 8 := by
    have hr0 : 0≤r-1 := sub_nonneg.mpr hr1
    have hd0 : 0≤(d:ℝ) := by positivity
    gcongr
    linarith
  exact hgap.trans (by convert hstep using 1; ring)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

theorem crossClip_volume_upper (α : ℝ) (ha : 1/2<α) (ha1 : α≤3/5)
    (hp : (Module.finrank ℝ F:ℝ)*(2*α-1)^2≤4) :
    (volume : Measure (ℝ × F)).real (crossOriginalProduct F α ∆ crossClipProduct F α) ≤
      8*Real.exp 8*(Module.finrank ℝ F:ℝ)*(2*α-1)^2*Real.sqrt (2*α-1)*
        (volume : Measure F).real (closedBall 0 1) := by
  let r := Real.sqrt (crossMaxSq α)
  let h := crossWaistEdge α
  have hα : 0<α := by linarith
  have hα' : α<1 := by linarith
  have hh : 0<h := crossWaistEdge_pos α ha hα'
  obtain ⟨hb,hb'⟩ := crossMaxSq_gap α ha ha1
  have hr : 1≤r := by simpa [r] using Real.sqrt_le_sqrt hb
  have hcompact : IsCompact (Icc (-h) h ×ˢ closedBall (0:F) r) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hfin : volume (Icc (-h) h ×ˢ (closedBall (0:F) r \ closedBall 0 1)) ≠ ⊤ :=
    measure_ne_top_of_subset (by intro x hx; exact ⟨hx.1,hx.2.1⟩) hcompact.measure_lt_top.ne
  have hvol := measureReal_mono (crossClip_difference_subset (F:=F) α ha hα') hfin
  change _ ≤ ((volume : Measure ℝ).prod (volume : Measure F)).real
    (Icc (-h) h ×ˢ (closedBall (0:F) r \ closedBall 0 1)) at hvol
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith),
    measureReal_sdiff (closedBall_subset_closedBall hr) isClosed_closedBall.measurableSet (isCompact_closedBall _ _).measure_lt_top.ne,
    addHaar_real_closedBall' _ _ (zero_le_one.trans hr)] at hvol
  change _ ≤ (h-(-h))*(r^(Module.finrank ℝ F)*(volume : Measure F).real (closedBall 0 1)-
    (volume : Measure F).real (closedBall 0 1)) at hvol
  have hgap := crossClip_shell_power α ha ha1 (Module.finrank ℝ F) hp
  have hheight := crossWaistEdge_bound α ha ha1
  have hp0 : 0≤2*α-1 := by linarith
  have hV : 0≤(volume : Measure F).real (closedBall 0 1) := measureReal_nonneg
  have hpow1 : 0≤r^(Module.finrank ℝ F)-1 := sub_nonneg.mpr (one_le_pow₀ hr)
  calc
    _ ≤ (2*h)*(r^(Module.finrank ℝ F)-1)*(volume : Measure F).real (closedBall 0 1) := by convert hvol using 1; ring
    _ ≤ (4*Real.sqrt (2*α-1))*(2*(Module.finrank ℝ F:ℝ)*(2*α-1)^2*Real.exp 8)*
        (volume : Measure F).real (closedBall 0 1) := by
      have hH : 2*h≤4*Real.sqrt (2*α-1) := by change h≤2*Real.sqrt (2*α-1) at hheight; linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul hH hgap hpow1 (by positivity)) hV
    _ = _ := by ring

end KiwiLean.S0006
