import KiwiLean.R007.ExactMacroPhysicalCovariance
import KiwiLean.R007.TerminalLocalLimit
/-! Genuine physical charge standard deviations of reserved consecutive
cells. The lattice likelihood uses its own sd; the pin uses M^(3/2).
Their ratio tends to the strictly positive continuum area variance
square root, computed on the real interval of the original reserve. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology Interval

def areaSD(a b:ℝ):ℝ:=sqrt (∫x in a..b,x^2*wingDensity x)

theorem reserve_sd_identity (M:ℝ)(mp:0<M)(L N:ℕ)(np:0<N):
    terminalSd N (L+1) (rawRates M mp L)/(M*sqrt M)=
    sqrt (rowVariance (@rawRates (2*N) M mp L) (scalarRecord M L id)):=by
  let p:=@rawRates (2*N) M mp L
  have v(w:Fin (2*N)→ℝ):0≤rowVariance p w:=sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (geoVar_nonneg _))
  have N0:0<(N:ℝ):=by exact_mod_cast np
  have S:=sqrt_pos.mpr mp
  apply (div_eq_iff (mul_pos mp S).ne').mpr
  change (N:ℝ)*sqrt (rowVariance p (scaleWeights N (L+1)))=
    sqrt (rowVariance p (scalarRecord M L id))*(M*sqrt M)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (v _),Real.sq_sqrt (v _)]
  unfold rowVariance
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl;intro i _
  unfold scaleWeights scalarRecord knot
  simp only [Nat.cast_add,Nat.cast_one,id_eq]
  field_simp [mp.ne',S.ne',N0.ne'];ring

theorem physical_reserve_sd {a b:ℝ}(ap:0<a)(ab:a≤b)(M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (L N:ℕ→ℕ)(np:∀n,0<N n)(left:Tendsto (fun n=>knot (M n) (L n) 0) atTop (𝓝 a))
    (right:Tendsto (fun n=>knot (M n) (L n) (2*N n)) atTop (𝓝 b)):
    Tendsto (fun n=>terminalSd (N n) (L n+1) (rawRates (M n) (P n) (L n))/(M n*sqrt (M n)))
       atTop (𝓝 (areaSD a b)):=by
  have H:=physical_covariance_limit ap M P large L _ left right ab id continuous_id
  exact (continuous_sqrt.continuousAt.tendsto.comp H).congr (fun n=>(reserve_sd_identity (M n) (P n) (L n) (N n) (np n)).symm)

theorem area_sd_positive {a b:ℝ}(ap:0<a)(ab:a<b):0<areaSD a b:=by
  let f:=fun x:ℝ=>x^2*lowerClipDensity a x
  have fc:Continuous f:=(continuous_id.pow 2).mul (clip_density_continuous ap)
  have lower(x:ℝ)(hx:x∈Icc a b): a^2*exp (-b)≤f x:=by
    dsimp only[f,lowerClipDensity];rw[max_eq_right hx.1];unfold wingDensity
    have xp:=ap.trans_le hx.1
    have E:=exp_pos (-x)
    have E':exp (-x)<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr xp)
    have J: (1-exp (-x))^2≤1:=by nlinarith only[E.le,E'.le,mul_nonneg E.le (sub_nonneg.mpr E'.le)]
    apply mul_le_mul (sq_le_sq' (by linarith) hx.1) _ (exp_pos _).le (sq_nonneg _)
    apply (exp_le_exp.mpr (neg_le_neg hx.2)).trans
    apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr E'))).mpr
    exact mul_le_of_le_one_right E.le J
  have G:=intervalIntegral.integral_mono_on (μ:=volume) ab.le (f:=fun _:ℝ=>a^2*exp (-b))
    intervalIntegrable_const (fc.intervalIntegrable _ _) lower
  rw [intervalIntegral.integral_const,smul_eq_mul] at G
  have pos:= (mul_pos (sub_pos.mpr ab) (mul_pos (sq_pos_of_pos ap) (exp_pos _))).trans_le G
  apply sqrt_pos.mpr
  convert pos using 1;apply intervalIntegral.integral_congr;intro x hx
  rw [uIcc_of_le ab.le] at hx
  change x^2*wingDensity x=x^2*wingDensity (max a x)
  rw [max_eq_right hx.1]

#print axioms physical_reserve_sd
#print axioms area_sd_positive
end KiwiLean.R007.BlockFourier.MacroBridge
