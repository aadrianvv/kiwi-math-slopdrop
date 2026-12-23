import KiwiLean.R404.Dec23SizeReading
/-! In the log-free scale-zero window the entire rare finite cluster-size
measure agrees to first order, uniformly over even moving arbitrary sets
of sizes, not just intervals. This does not claim nonzero crossover tilts. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

private theorem close_mass_of_sqrt {ι:Type*}{L:Filter ι}{A B:ι→ℝ}{K:ℝ}
    (Ap:∀ᶠ i in L,0≤A i)(Bp:∀ᶠ i in L,0≤B i)(bound:∀ᶠ i in L,B i≤K)
    (close:Tendsto (fun i=>sqrt (A i)-sqrt (B i)) L (𝓝 0)):
    Tendsto (fun i=>A i-B i) L (𝓝 0):=by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have H: Tendsto (fun i=>|sqrt (A i)-sqrt (B i)|) L (𝓝 0):=(tendsto_zero_iff_abs_tendsto_zero _).mp close
  have out:Tendsto (fun i=>|sqrt (A i)-sqrt (B i)| *(1+2*sqrt K)) L (𝓝 0):=by
    simpa only [zero_mul] using H.mul_const (1+2*sqrt K)
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ out
  filter_upwards [Ap,Bp,bound,H.eventually (eventually_lt_nhds zero_lt_one)] with i a b ub d
  have f:A i-B i=(sqrt (A i)-sqrt (B i))*(sqrt (A i)+sqrt (B i)):=by
    nlinarith only [Real.sq_sqrt a,Real.sq_sqrt b]
  rw [f,abs_mul,abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (by linarith only [le_abs_self (sqrt (A i)-sqrt (B i)),d,Real.sqrt_le_sqrt ub]) (abs_nonneg _)

theorem rare_finite_size_transport {ι:Type*}{L:Filter ι}{c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (R:ι→ℝ)(grow:Tendsto R L atTop)(p:ι→Icc (0:ℝ) 1)(J:ι→Set ℕ)
    (tilt:Tendsto (fun i=>|2*(p i:ℝ)-1| *(R i)^(91/96:ℝ)) L (𝓝 0))
    {K:ℝ}(rare:∀ᶠ i in L,(R i)^armExponent*(siteLaw critical).real (trueSizes (J i))≤K):
    Tendsto (fun i=>(R i)^armExponent*((siteLaw (p i)).real (trueSizes (J i))-
      (siteLaw critical).real (trueSizes (J i)))) L (𝓝 0):=by
  obtain ⟨C,_Cp,H⟩:=all_disk_readouts_from_critical_arm cp lim
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have ap:0<armExponent:=by norm_num [armExponent]
  obtain ⟨T,T1,big⟩:∃T:ℝ,1≤T ∧ (2*(c+1)+1)/ε<T^armExponent:=
    ((eventually_ge_atTop (1:ℝ)).and ((tendsto_rpow_atTop ap).eventually_gt_atTop _)).exists
  have Tp:0<T:=zero_lt_one.trans_le T1
  have cap:2*(c+1)+1<ε*T^armExponent:=by simpa only [mul_comm] using (div_lt_iff₀ ep).mp big
  let S:=fun i=>T*R i
  have sg:Tendsto S L atTop:=grow.const_mul_atTop Tp
  have st:Tendsto (fun i=>|2*(p i:ℝ)-1| *(S i)^(91/96:ℝ)) L (𝓝 0):=by
    apply (show Tendsto (fun i=>T^(91/96:ℝ)*(|2*(p i:ℝ)-1| *(R i)^(91/96:ℝ))) L (𝓝 0) from
      by simpa only [mul_zero] using tilt.const_mul (T^(91/96:ℝ))).congr'
    filter_upwards [grow.eventually_ge_atTop (0:ℝ)] with i r0
    rw [show S i=T*R i from rfl,Real.mul_rpow Tp.le r0];ring
  have posArm:=moving_arm_same_amplitude cp lim S sg p st
  have negArm:=lim.comp sg
  let pc:=fun i=>(siteLaw critical).real (eventOf (recorded (S i) (J i)))
  let pp:=fun i=>(siteLaw (p i)).real (eventOf (recorded (S i) (J i)))
  let B:=fun i=>(S i)^armExponent*pc i
  let A:=fun i=>(S i)^armExponent*pp i
  have fa:=posArm.eventually (eventually_lt_nhds (show c<c+1 by linarith))
  have fc:=negArm.eventually (eventually_lt_nhds (show c<c+1 by linarith))
  have Bnd:∀ᶠi in L,B i≤T^armExponent*K+(c+1):=by
    filter_upwards [fc,rare,grow.eventually_ge_atTop (0:ℝ)] with i h hK r0
    have sc:(S i)^armExponent=T^armExponent*(R i)^armExponent:=Real.mul_rpow Tp.le r0
    have s0:=Real.rpow_nonneg (mul_nonneg Tp.le r0) armExponent
    have er:=abs_le.mp (localization_cost critical (S i) (J i))
    have obs:pc i ≤ (siteLaw critical).real (trueSizes (J i))+diskProb (S i):=by
      change _≤_+euclideanArmProb critical _;dsimp only [pc];linarith only [er.1]
    calc B i≤(S i)^armExponent*((siteLaw critical).real (trueSizes (J i))+diskProb (S i)):=mul_le_mul_of_nonneg_left obs s0
         _≤T^armExponent*K+(c+1):=by
            rw [mul_add];apply add_le_add _ h.le
            rw [sc,mul_assoc];exact mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg Tp.le _)
  have diff:Tendsto (fun i=>sqrt (A i)-sqrt (B i)) L (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _
      (show Tendsto (fun i=>C*(|2*(p i:ℝ)-1| *(S i)^(91/96:ℝ))) L (𝓝 0) from by simpa only [mul_zero] using st.const_mul C)
    filter_upwards [st.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)),sg.eventually_ge_atTop (1:ℝ)] with i small large
    apply H _ large (recorded (S i) (J i))
    exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow large (by norm_num))).trans small.le
  have G0 (f:ι→ℝ)(hn:∀i,0≤f i):∀ᶠ i in L,0≤(S i)^armExponent*f i:=by
    filter_upwards [sg.eventually_ge_atTop (0:ℝ)] with i si
    exact mul_nonneg (Real.rpow_nonneg si _) (hn i)
  have tiny:∀ᶠ i in L,|A i-B i|<1:=
    ((tendsto_zero_iff_abs_tendsto_zero _).mp (close_mass_of_sqrt (G0 pp (fun _=>measureReal_nonneg)) (G0 pc (fun _=>measureReal_nonneg)) Bnd diff)).eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [tiny,fa,fc,grow.eventually_ge_atTop (0:ℝ)] with i one escp escc r0
  let a:=(siteLaw (p i)).real (trueSizes (J i))
  let b:=(siteLaw critical).real (trueSizes (J i))
  let scale:=(S i)^armExponent
  have sf:0≤scale:=Real.rpow_nonneg (mul_nonneg Tp.le r0) _
  have ep₁:scale*|a-pp i|≤c+1:=(mul_le_mul_of_nonneg_left (localization_cost (p i) (S i) (J i)) sf).trans escp.le
  have ep₂:scale*|pc i-b|≤c+1:=by
    rw [abs_sub_comm];exact (mul_le_mul_of_nonneg_left (localization_cost critical (S i) (J i)) sf).trans escc.le
  have center:scale*|pp i-pc i|≤1:=by
    rw [←abs_of_nonneg sf,←abs_mul,mul_sub];exact one.le
  have tri:|a-b|≤|a-pp i|+|pp i-pc i|+|pc i-b|:=
    (abs_sub_le a (pc i) b).trans (add_le_add (abs_sub_le a (pp i) (pc i)) le_rfl)
  have all:scale*|a-b|≤2*(c+1)+1:=by
    have t:=mul_le_mul_of_nonneg_left tri sf
    rw [mul_add,mul_add] at t
    linarith only [t,ep₁,ep₂,center]
  have changeScale:scale=T^armExponent*(R i)^armExponent:=Real.mul_rpow Tp.le r0
  rw [changeScale,mul_assoc] at all
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (Real.rpow_nonneg r0 _)]
  exact (lt_of_mul_lt_mul_left (all.trans_lt (cap.trans_eq (mul_comm _ _))) (Real.rpow_nonneg Tp.le _))

#print axioms rare_finite_size_transport
end KiwiLean.R404.Triangular.BoardExposure