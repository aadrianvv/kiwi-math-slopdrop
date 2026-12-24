import KiwiLean.R404.Dec23AnimalCentral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! An entropy-sensitive true relative change estimate for an actual
cluster-size atom. It applies without polynomial regularization or a
power-law lower bound. No differentiated Fourier estimate is used. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem finite_entropy_ratio {n:ℕ} (hn:0<n) (p:Icc (0:ℝ) 1) {h:ℝ}
    (h2:2≤h) (cap:h≤(n:ℝ)/4) (floor:exp (-h)≤fullVolumeMass critical n)
    (small:sqrt ((n:ℝ)*h)*|2*(p:ℝ)-1|≤1) :
    |fullVolumeMass p n/fullVolumeMass critical n-1| ≤
      exp (100*(sqrt ((n:ℝ)*h)*|2*(p:ℝ)-1|))-1+2*exp (-19*h) := by
  let x:ℝ:=n
  let t:=sqrt (h/x)
  let s:=sqrt (x*h)
  let u:=2*(p:ℝ)-1
  let a:=s*|u|
  let W:=80*s
  have xp:0<x:=Nat.cast_pos.mpr hn
  have hp:0<h:=by linarith
  have tp:0<t:=Real.sqrt_pos.mpr (div_pos hp xp)
  have st0:0<s:=Real.sqrt_pos.mpr (mul_pos xp hp)
  have t2:t^2=h/x:=Real.sq_sqrt (div_pos hp xp).le
  have prod:x*t^2=h:=by rw [t2];field_simp
  have se:s=x*t := by
    change sqrt (x*h)=x*t
    rw [←Real.sqrt_sq (mul_pos xp tp).le]
    congr 1
    rw [mul_pow,t2];field_simp
  have st:s*t=h:=by rw [se];nlinarith only [prod]
  have cutoff:t≤1/2:=by
    have rat:h/x≤1/4 := (div_le_iff₀ xp).2 (by change h≤x/4 at cap;linarith only [cap])
    nlinarith only [sq_nonneg (t-1/2),t2,rat,tp]
  have room:|u|≤t/2:=by
    apply le_of_mul_le_mul_left _ st0
    apply small.trans
    nlinarith only [st,h2]
  have W0:0≤W:=by dsimp only [W];positivity
  have H:=true_cluster_atom_tilt hn tp.le cutoff room W0
  have pv:animalProbability u (room.trans (by linarith only [cutoff]))=p:=by
    apply Subtype.ext;change (1+(2*(p:ℝ)-1))/2=p;ring
  dsimp only at H
  rw [pv] at H
  have E:20*x*t^2-t*W/2= -20*h:=by dsimp only [W];nlinarith only [prod,st]
  have a0:0≤a:=mul_nonneg st0.le (abs_nonneg _)
  have Wj:W*|u|=80*a:=by dsimp only [W,a];ring
  have u2:x*u^2≤a:=by
    have uu:|u|≤t:=room.trans (by linarith only [tp])
    have h':=mul_le_mul_of_nonneg_right uu (abs_nonneg u)
    rw [←sq_abs u,pow_two]
    dsimp only [a];rw [se]
    exact (mul_le_mul_of_nonneg_left h' xp.le).trans_eq (by ring)
  let c:=fullVolumeMass critical n
  let y:=fullVolumeMass p n
  have cp:0<c:=(Real.exp_pos _).trans_le floor
  have yp:0≤y:=measureReal_nonneg
  have err1 : y≤exp (100*a)*c+2*exp (-20*h) := by
    apply H.1.trans
    rw [show (n:ℝ)=x from rfl,E,Wj]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (show 80*a≤100*a by linarith only [a0])) cp.le) le_rfl
  have err2 : c≤exp (100*a)*y+2*exp (-20*h) := by
    apply H.2.trans
    rw [show (n:ℝ)=x from rfl,E,Wj]
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (show 80*a+20*x*u^2≤100*a by nlinarith only [u2])) yp) le_rfl
  have exp1:1≤exp (100*a) := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0≤100*a by positivity)
  have diff:|y-c|≤(exp (100*a)-1)*c+2*exp (-20*h) := by
    rcases le_total c y with cy|yc
    · rw [abs_of_nonneg (sub_nonneg.mpr cy)];linarith only [err1]
    · rw [abs_of_nonpos (sub_nonpos.mpr yc)]
      have bound:=mul_le_mul_of_nonneg_left yc (sub_nonneg.mpr exp1)
      linarith only [err2,bound]
  have err:exp (-20*h)≤exp (-19*h)*c := by
    rw [show -20*h= -19*h+(-h) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left floor (Real.exp_pos _).le
  change |y/c-1|≤exp (100*a)-1+2*exp (-19*h)
  rw [div_sub_one cp.ne',abs_div,abs_of_pos cp]
  apply (div_le_iff₀ cp).2
  nlinarith only [diff,err]

/-- At every n with a known actual entropy floor this is a relative
limit of genuine, unregularized probabilities. -/
theorem entropy_ratio_limit {p:ℕ→Icc (0:ℝ) 1} {h:ℕ→ℝ}
    (hu:Tendsto h atTop atTop) (cap:∀ᶠ n:ℕ in atTop,h n≤(n:ℝ)/4)
    (floor:∀ᶠ n:ℕ in atTop,exp (-(h n))≤fullVolumeMass critical n)
    (scale:Tendsto (fun n:ℕ=>sqrt ((n:ℝ)*h n)*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  have arg:=scale.const_mul 100
  have z:Tendsto (fun n:ℕ=>100*(sqrt ((n:ℝ)*h n)*|2*(p n:ℝ)-1|)) atTop (𝓝 0) := by
    simpa only [mul_zero] using arg
  have a:Tendsto (fun n:ℕ=>exp (100*(sqrt ((n:ℝ)*h n)*|2*(p n:ℝ)-1|))-1) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.exp_zero,sub_self] using (Real.continuous_exp.continuousAt.tendsto.comp z).sub_const 1
  have b:Tendsto (fun n:ℕ=>2*exp (-19*h n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (by norm_num : (-19:ℝ)<0))).const_mul 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ (by simpa only [add_zero] using a.add b)
  filter_upwards [hu.eventually_ge_atTop 2,cap,floor,scale.eventually (eventually_lt_nhds zero_lt_one),
    eventually_gt_atTop (0:ℕ)] with n h c f s hn
  simpa only [Real.norm_eq_abs] using finite_entropy_ratio hn (p n) h c f s.le

#print axioms finite_entropy_ratio
#print axioms entropy_ratio_limit
end KiwiLean.R404.Triangular
