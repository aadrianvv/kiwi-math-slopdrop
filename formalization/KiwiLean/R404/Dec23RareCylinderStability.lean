import KiwiLean.R404.Dec23CylinderEnvelope

/-! Uniform relative stability of every polynomial-probability cylinder, including rare
lattice arm cylinders. The budget N is an *upper bound* on the number of sites, so
the estimates hold simultaneously at every smaller radius. Adapted from the native
tilt calculation for fixed-size lattice animals in Dec23AnimalCentral. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory Real
open KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem central_cylinder_comparison (H:ℝ) (H0:0≤H) :
    ∀ᶠ n:ℕ in atTop, ∀ (S:Finset Site) (E:Set Config), EventReads S E → S.card≤n → ∀p:Icc (0:ℝ) 1,
      sizeObservationScale n*|2*(p:ℝ)-1|≤1 →
      |(siteLaw p).real E-(siteLaw critical).real E| ≤
      (exp ((80*(H+1)+20)*(sizeObservationScale n*|2*(p:ℝ)-1|))-1)*(siteLaw critical).real E +
      2*(n:ℝ)^(-(H+1)) := by
  let A:=H+1
  have Ap:0<A:=by dsimp only [A];linarith
  have A1:1≤A:=by dsimp only [A];linarith
  have base:Tendsto (fun n:ℕ=>log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=by
    change Tendsto ((fun x:ℝ=>log x/x) ∘ (Nat.cast:ℕ→ℝ)) atTop (𝓝 0)
    exact isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have cut:Tendsto (fun n:ℕ=>A*sqrt (log (n:ℝ)/(n:ℝ))) atTop (𝓝 0):=by
    simpa only [Real.sqrt_zero,mul_zero] using (base.sqrt.const_mul A)
  have largeLog:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),largeLog.eventually_ge_atTop 2,cut.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))] with n hn log2 cutoff S E read sites p small
  let x:ℝ:=n
  let b:=sqrt (log x/x)
  let t:=A*b
  let s:=sizeObservationScale n
  let u:=2*(p:ℝ)-1
  let W:=80*x*t
  have xp:0<x:=Nat.cast_pos.mpr hn
  have lp:0<log x:=by change 2≤log x at log2;linarith
  have bp:0<b:=Real.sqrt_pos.mpr (div_pos lp xp)
  have tp:0<t:=mul_pos Ap bp
  have b2:b^2=log x/x:=Real.sq_sqrt (div_pos lp xp).le
  have b2x:x*b^2=log x:=by rw [b2];field_simp
  have sx:s=x*b:=by
    change sqrt (x*log x)=x*b
    rw [←Real.sqrt_sq (mul_pos xp bp).le]
    congr 1
    rw [mul_pow,b2]
    field_simp
  have sp:0<s:=by rw [sx];exact mul_pos xp bp
  have sb:s*b=log x:=by rw [sx];nlinarith only [b2x]
  have us:s*|u|≤1:=small
  have ub:|u|≤b:=le_of_mul_le_mul_left (us.trans (by rw [sb];linarith only [log2])) sp
  have room:|u|≤t/2:=by
    apply le_of_mul_le_mul_left _ sp
    apply us.trans
    have eq:s*(t/2)=A*log x/2:=by dsimp only [t];rw [←sb];ring
    rw [eq];linarith only [mul_le_mul_of_nonneg_right A1 lp.le,log2]
  have W0:0≤W:=by dsimp only [W];positivity
  have h:=cylinder_envelope read sites tp.le (show t≤1/2 from cutoff.le) room W0
  have pv:animalProbability u (room.trans (by linarith only [cutoff]))=p:=by
    apply Subtype.ext;change (1+(2*(p:ℝ)-1))/2=p;ring
  dsimp only at h
  rw [pv] at h
  have t2:x*t^2=A^2*log x:=by dsimp only [t];rw [mul_pow,←b2x];ring
  have ex:exp (20*x*t^2-t*W/2)≤x^(-A):=by
    rw [Real.rpow_def_of_pos xp]
    apply Real.exp_le_exp.mpr
    have qA:A≤20*A^2:=by nlinarith only [A1,sq_nonneg (A-1)]
    calc
      _ = -20*(x*t^2):=by dsimp only [W];ring
      _ = -20*(A^2*log x):=by rw [t2]
      _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_right qA lp.le]
  let J:=(80*A+20)*(s*|u|)
  have j0:0≤J:=by dsimp only [J];positivity
  have Wu:W*|u|=80*A*(s*|u|):=by dsimp only [W,t];rw [sx];ring
  have basic:W*|u|≤J:=by dsimp only [J];rw [Wu];nlinarith only [mul_nonneg sp.le (abs_nonneg u)]
  have accurate:W*|u|+20*x*u^2≤J:=by
    have st:=mul_le_mul_of_nonneg_right ub (abs_nonneg u)
    rw [←pow_two,sq_abs] at st
    have sc:=mul_le_mul_of_nonneg_left st xp.le
    dsimp only [J]
    rw [Wu,sx]
    nlinarith only [sc]
  have qr:0≤(siteLaw critical).real E:=measureReal_nonneg
  have qu:0≤(siteLaw p).real E:=measureReal_nonneg
  have right:=h.1.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr basic) qr) (mul_le_mul_of_nonneg_left ex (by norm_num)))
  have left:=h.2.trans (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr accurate) qu) (mul_le_mul_of_nonneg_left ex (by norm_num)))
  change |(siteLaw p).real E-(siteLaw critical).real E|≤(exp J-1)*(siteLaw critical).real E+2*x^(-A)
  rcases le_total ((siteLaw critical).real E) ((siteLaw p).real E) with pos|neg
  · rw [abs_of_nonneg (sub_nonneg.mpr pos)]
    linarith only [right]
  · rw [abs_of_nonpos (sub_nonpos.mpr neg)]
    have step:=mul_le_mul_of_nonneg_left neg (sub_nonneg.mpr (by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr j0))
    linarith only [left,step]


theorem stable_rare_cylinders {b H:ℝ} (bp:0<b) (H0:0≤H) :
    ∃ e:ℝ,0<e ∧ ∀ᶠ N:ℕ in atTop, ∀(S:Finset Site) (A:Set Config),
      EventReads S A → S.card≤N → b*(N:ℝ)^(-H)≤(siteLaw critical).real A →
      ∀ p:Icc (0:ℝ) 1, sizeObservationScale N*|2*(p:ℝ)-1|≤e →
        (siteLaw critical).real A/2 ≤ (siteLaw p).real A ∧
        (siteLaw p).real A ≤ 2*(siteLaw critical).real A := by
  let C := 80*(H+1)+20
  have Cp : 0<C := by dsimp only [C];linarith
  let e := min 1 (log (5/4)/C)
  have ep : 0<e := lt_min zero_lt_one (div_pos (Real.log_pos (by norm_num)) Cp)
  refine ⟨e,ep,?_⟩
  have large : ∀ᶠ N:ℕ in atTop, 8/b≤(N:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [central_cylinder_comparison H H0,large,eventually_gt_atTop (0:ℕ)] with N G big hp S A read room low p small
  have Np : 0<(N:ℝ) := Nat.cast_pos.mpr hp
  let q := (siteLaw critical).real A
  let r := (siteLaw p).real A
  have q0 : 0≤q := measureReal_nonneg
  have h := G S A read room p (small.trans (min_le_left _ _))
  have g : exp (C*(sizeObservationScale N*|2*(p:ℝ)-1|))≤5/4 := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<5/4)]
    apply Real.exp_le_exp.mpr
    rw [mul_comm C]
    exact (le_div_iff₀ Cp).mp (small.trans (min_le_right _ _))
  have Nbig := (div_le_iff₀ bp).mp big
  have floor : 2*(N:ℝ)^(-(H+1))≤q/4 := by
    rw [neg_add,Real.rpow_add Np,Real.rpow_neg_one]
    have base := mul_le_mul_of_nonneg_right Nbig (Real.rpow_nonneg Np.le (-H))
    change b*(N:ℝ)^(-H)≤q at low
    have low' := mul_le_mul_of_nonneg_left low Np.le
    rw [←div_eq_mul_inv]
    field_simp [Np.ne']
    nlinarith only [base,low']
  change |r-q|≤(exp (C*(sizeObservationScale N*|2*(p:ℝ)-1|))-1)*q+2*(N:ℝ)^(-(H+1)) at h
  have bd := h.trans (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right g 1) q0) floor)
  obtain ⟨l,r'⟩ := abs_le.mp bd
  constructor <;> linarith

#print axioms central_cylinder_comparison
#print axioms stable_rare_cylinders
end KiwiLean.R404.Triangular.RecordCross
end
