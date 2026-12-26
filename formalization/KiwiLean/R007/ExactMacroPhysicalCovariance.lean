import KiwiLean.R007.ExactMacroRiemann
import KiwiLean.R007.EarlyWingCoupling
import KiwiLean.R007.BoltzmannCLT
/-! Compute every projected covariance of the actual late Boltzmann
wing by an ordinary integral.  The lower cutoff c only extends the
integrand continuously outside the observed interval; all physical
cells in this limit have their original geometric variances. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology Interval

def wingDensity(x:ℝ):ℝ:=exp (-x)/(1-exp (-x))^2
def lowerClipDensity(c x:ℝ):ℝ:=wingDensity (max c x)
def rawRates {w:ℕ}(M:ℝ)(mp:0<M)(L:ℕ):Fin w→unitInterval:=fun i=>geomSuccess (boltzTilt M mp) (L+i.val)
def scalarRecord {w:ℕ}(M:ℝ)(L:ℕ)(f:ℝ→ℝ):Fin w→ℝ:=fun i=>f (knot M L (i.val+1))/sqrt M

theorem clip_density_continuous {c:ℝ}(cp:0<c):Continuous (lowerClipDensity c):=by
  unfold lowerClipDensity wingDensity
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x;exact pow_ne_zero _ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (cp.trans_le (le_max_left ..))))).ne'

theorem exact_node_rate {M:ℝ}(mp:0<M)(L w:ℕ)(i:Fin w):
    geoVar (rawRates M mp L i)=wingDensity (knot M L (i.val+1)):=by
  rw [rawRates,boltzmann_success_as_exp]
  simp only [geoVar,expSuccess,wingDensity,knot,Nat.cast_add,Nat.cast_one,sub_sub_cancel,add_assoc]

theorem covariance_riemann {M c:ℝ}(mp:0<M)(L w:ℕ)(lower:c≤knot M L 0)(f:ℝ→ℝ):
    rowVariance (@rawRates w M mp L) (scalarRecord M L f)=
      rightSum M L w (fun x=>f x^2*lowerClipDensity c x):=by
  unfold rowVariance rightSum
  rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>f (knot M L (i+1))^2*lowerClipDensity c (knot M L (i+1))) w,Finset.sum_div]
  apply sum_congr rfl;intro i _
  have K:c≤knot M L (i.val+1):=by
    apply lower.trans;unfold knot;apply div_le_div_of_nonneg_right _ mp.le
    push_cast;linarith only[(Nat.cast_nonneg i.val:0≤(i.val:ℝ))]
  rw [exact_node_rate,scalarRecord,div_pow,sq_sqrt mp.le,lowerClipDensity,max_eq_right K];ring

theorem physical_covariance_limit {a b:ℝ}(ap:0<a)(M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (L w:ℕ→ℕ)(left:Tendsto (fun n=>knot (M n) (L n) 0) atTop (𝓝 a))
    (right:Tendsto (fun n=>knot (M n) (L n) (w n)) atTop (𝓝 b))(ab:a≤b)
    (f:ℝ→ℝ)(fc:Continuous f):
    Tendsto (fun n=>rowVariance (@rawRates (w n) (M n) (P n) (L n)) (scalarRecord (M n) (L n) f))
      atTop (𝓝 (∫x in a..b,f x^2*wingDensity x)):=by
  let c:=a/2
  have cp:0<c:=half_pos ap
  have lim:=physical_right_sum_limit M P large L w left right (fun x=>f x^2*lowerClipDensity c x)
      ((fc.pow 2).mul (clip_density_continuous cp))
  have eq:(∫x in a..b,f x^2*lowerClipDensity c x)=(∫x in a..b,f x^2*wingDensity x):=by
    apply intervalIntegral.integral_congr
    intro x hx;rw [uIcc_of_le ab] at hx
    change f x^2*lowerClipDensity c x=f x^2*wingDensity x
    rw [lowerClipDensity,max_eq_right ((show c≤a by dsimp[c];linarith).trans hx.1)]
  rw [eq] at lim
  apply lim.congr'
  filter_upwards [left.eventually (Ici_mem_nhds (half_lt_self ap))] with n hn
  exact (covariance_riemann (P n) (L n) (w n) hn f).symm

#print axioms physical_covariance_limit
end KiwiLean.R007.BlockFourier.MacroBridge

