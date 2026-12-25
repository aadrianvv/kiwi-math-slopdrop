import KiwiLean.R007.ExactTemperatureHarmonic
/-! Remove all hidden row/packet parameters from the actual two-sided
change-of-temperature price. For d/M bounded, the output depends only
on the displayed scalar parameters. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real Finset Filter MeasureTheory ProbabilityTheory KiwiLean.R007.Switch
open scoped ENNReal NNReal Classical

def signPrice {M:ℝ} (p:0<M) (d:ℕ):=(pairLaw (boltzTilt M p) d).real (event d)

theorem signs_at_two_temperatures {d:ℕ} (dpos:0<d) {M a b:ℝ}
    (p:0<M) (pa:0<a) (a2:a≤2) (bd:(d:ℝ)/M≤b) (ba:(d:ℝ)/(a*M)≤b)
    {t u v:ℝ} (pt:0≤t) (st:t≤1/4) (vp:0≤v)
    (s:ℕ) (bu:2*u≤a*s) (bv:2*u≤s) :
    let E:=signPrice p d;let E':=signPrice (mul_pos pa p) d
    let V:=8*(exp b+1)*|a-1| *M*(1+log d)
    let D:=2*(d+1)*exp (-t*u+t^2*V)
    let F:=exp (2*(s:ℝ)*(v+s)/((d:ℝ)*exp (-b)))
    let R:=2*exp (-2*v^2/d)
    E≤F*(E'+D)+R ∧ E'≤F*(E+D)+R :=by
  intro E E' V D F R
  let J:=lateSites d
  let c:=(d:ℝ)*exp (-b)/2
  have P:0<(d:ℝ):=by exact_mod_cast dpos
  have pc:0<c:=by dsimp[c];positivity
  have Z:=thermal_center p bd
  have Z':=thermal_center (mul_pos pa p) ba
  have row {Q:ℝ} (Qp:0<Q) (ub:(d:ℝ)/Q≤b) (i:Fin d) : ((i.val:ℝ)+1)/Q≤b:=
    (div_le_div_of_nonneg_right (by exact_mod_cast i.isLt : (i.val:ℝ)+1≤d) Qp.le).trans ub
  have late(j:Fin d)(hj:j∈J):d≤2*(j.val+1):=(Finset.mem_filter.mp hj).2
  have B:=two_sided_actual p pa a2 (row p bd) (fun i=>by
    rw [div_div];simpa only [mul_comm M a] using row (mul_pos pa p) ba i) pt st s bu bv J late v vp (pc.trans_le Z) (pc.trans_le Z')
  have FD (z:ℝ) (hz:c≤z):fee s v z≤F:=by
    unfold fee
    apply exp_le_exp.mpr
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) pc hz) (by positivity:0≤(s:ℝ))).trans_eq
    dsimp[c];ring
  have cr:(J.card:ℝ)≤d:=by exact_mod_cast (Finset.card_le_univ J |>.trans_eq (Fintype.card_fin d))
  have cp:(0:ℝ)<J.card:=by exact_mod_cast (show 0<J.card by have:=late_half d;change d≤2*J.card at this;omega)
  have missB:miss J.card v≤R:=by
    unfold miss R
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    have d1:(v^2)/(d/2:ℝ)≤(v^2)/(J.card/2:ℝ):=div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
    calc _ = -(v^2/((J.card:ℝ)/2)) := by field_simp [cp.ne'];ring
         _ ≤ -(v^2/((d:ℝ)/2)) := neg_le_neg d1
         _ = _ := by ring
  have DB:=uniform_dose p d (a:=a) (b:=b) u t
  have nn:0≤dose d a M b t u:=by unfold dose;positivity
  have ge {e:ℝ} (he:0≤e) (z:ℝ) (hz:c≤z):
      fee s v z*(e+dose d a M b t u)+miss J.card v ≤ F*(e+D)+R:=by
    exact add_le_add (mul_le_mul (FD z hz) (add_le_add_right DB _) (add_nonneg he nn) (exp_pos _).le) missB
  exact ⟨B.1.trans (ge measureReal_nonneg _ Z),B.2.trans (ge measureReal_nonneg _ Z')⟩

#print axioms signs_at_two_temperatures
end KiwiLean.R007.BlockFourier.Temperature

