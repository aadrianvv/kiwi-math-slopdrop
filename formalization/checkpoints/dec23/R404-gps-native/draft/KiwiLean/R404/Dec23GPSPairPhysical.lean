import KiwiLean.R404.Dec23GPSPairHalfPower

/-! No Poisson simplicity is assumed at the lattice stage. Two distinct
actual retained switches separated by o(R) have vanishing probability
at the squared native clock rate, uniformly for real mesh parameters. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical Topology
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks GPSScale

theorem pair_risk_mesh (S:Finset Site) (p q:Bias) {R c e A B C L:ℝ}
    (cp:0<c) (ep:0<e) (rp:0<R) (coarse:2≤c*R) (fine:1≤e*R) (tiny:e≤c/32)
    (a0:0≤A) (b0:0≤B) (c0:0≤C)
    (micro:∀n:ℕ,frozenCost p 0 (2^n)≤A/alpha^n)
    (outer:∀l j:ℕ,l<j→frozenCost p (2^l) (2^j)≤B*((2:ℝ)^l/(2:ℝ)^j))
    (size:(S.card:ℝ)≤C*R^2) (rate:q.val*R^(3/4:ℝ)≤L):
    ((siteLaw p).prod (siteLaw q)).real (neighborAlarm S ⌊e*R⌋₊ ⌊c*R⌋₊)≤
      C*L*(max (400*A) (100*(A*alpha^3)^2*B)/(gamma-1)*(4/c)*L)*(2*e)^(1/2:ℝ):=by
  let k:=⌊e*R⌋₊;let K:=Nat.log 2 k;let j:=Nat.log 2 ⌊c*R⌋₊
  let D:=max (400*A) (100*(A*alpha^3)^2*B)/(gamma-1)
  have D0:0≤D:=div_nonneg ((mul_nonneg (by norm_num) a0).trans (le_max_left _ _)) (sub_nonneg.mpr mixed_choices.2.2.2.le)
  have kp:1≤k:=Nat.le_floor (by simpa using fine)
  have ks:(k:ℝ)≤e*R:=Nat.floor_le (mul_nonneg ep.le rp.le)
  obtain ⟨kbin,separate,_,_⟩:=normalized_scales cp ep rp coarse kp ks tiny
  have Klo:2^K≤k:=(bin k kp).1
  have wide:K+2<j:=by
    by_contra! h
    have H:=Nat.pow_le_pow_right (by decide:0<2) h
    change 2^j≤2^(K+2) at H;rw [pow_add] at H
    change 4*k<2^j at separate;omega
  have cut:2^j≤⌊c*R⌋₊:=Nat.pow_log_le_self _ (by have M:1≤⌊c*R⌋₊:=Nat.le_floor (by norm_num;linarith);omega)
  have mono:neighborAlarm S k ⌊c*R⌋₊⊆neighborAlarm S k (2^j):=by
    rintro u ⟨x,hx,z,nz,sep,⟨⟨left,right⟩,active⟩⟩
    have op:1≤2^j:=Nat.one_le_pow _ _ (by decide)
    exact ⟨x,hx,z,nz,sep,⟨physical_mono op cut left,physical_mono op cut right⟩,active⟩
  have bill:=(measureReal_mono (μ:=(siteLaw p).prod (siteLaw q)) mono).trans
    (finite_pair_halfpower S p q a0 b0 micro outer k K j kbin wide)
  have split:R^(3/4:ℝ)*R^(5/4:ℝ)=R^2:=by rw [←Real.rpow_add rp];norm_num
  have small:=half_power_price cp ep rp coarse kp ks q.property.1 D0 rate
  change _≤C*L*(D*(4/c)*L)*(2*e)^(1/2:ℝ)
  refine bill.trans ?_
  have S0:0≤gamma^(K+1):=pow_nonneg (zero_le_one.trans mixed_choices.2.2.2.le) _
  have bill':(S.card:ℝ)*D*(q:ℝ)^2*(1/(2:ℝ)^j)*gamma^(K+1)≤
      (C*R^2)*D*(q:ℝ)^2*(1/(2:ℝ)^j)*gamma^(K+1):=by gcongr
  apply bill'.trans
  calc _ = (C*((q:ℝ)*R^(3/4:ℝ)))*(R^(5/4:ℝ)*(D*(q:ℝ)*(1/(2:ℝ)^j)*gamma^(K+1))):=by rw [←split];ring
       _ ≤ (C*L)*((D*(4/c)*L)*(2*e)^(1/2:ℝ)):=mul_le_mul (mul_le_mul_of_nonneg_left rate c0) small
          (by positivity) (mul_nonneg c0 ((mul_nonneg q.property.1 (Real.rpow_nonneg rp.le _)).trans rate))
       _ = _:=by ring

theorem no_close_switches (S:ℝ→Finset Site) (p:Bias) (q:ℝ→Bias) {c A B C L:ℝ} (cp:0<c)
    (a0:0≤A) (b0:0≤B) (c0:0≤C) (micro:∀n:ℕ,frozenCost p 0 (2^n)≤A/alpha^n)
    (outer:∀l j:ℕ,l<j→frozenCost p (2^l) (2^j)≤B*((2:ℝ)^l/(2:ℝ)^j))
    (size:∀ᶠ R in atTop,((S R).card:ℝ)≤C*R^2) (rate:∀ᶠ R in atTop,(q R).val*R^(3/4:ℝ)≤L):
    ∀δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,
      ((siteLaw p).prod (siteLaw (q R))).real (neighborAlarm (S R) ⌊e*R⌋₊ ⌊c*R⌋₊)<δ:=by
  intro δ dp
  let Z:=C*L*(max (400*A) (100*(A*alpha^3)^2*B)/(gamma-1)*(4/c)*L)
  have toZero:Tendsto (fun e:ℝ=>Z*(2*e)^(1/2:ℝ)) (𝓝[>] 0) (𝓝 0):=by
    have con:ContinuousAt (fun e:ℝ=>Z*(2*e)^(1/2:ℝ)) 0:=by fun_prop (disch:=norm_num)
    simpa [Real.zero_rpow (by norm_num:(1/2:ℝ)≠0)] using con.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show 0<c/32 by positivity)).filter_mono nhdsWithin_le_nhds,
    toZero.eventually (eventually_lt_nhds dp)] with e ep small bill
  have pos:0<e:=ep
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2/c),eventually_ge_atTop (1/e),size,rate] with R rp coarse fine many clock
  have room:2≤c*R:=by rw [mul_comm];exact (div_le_iff₀ cp).mp coarse
  have enough:1≤e*R:=by rw [mul_comm];exact (div_le_iff₀ pos).mp fine
  exact (pair_risk_mesh (S R) p (q R) cp pos rp room enough small.le a0 b0 c0 micro outer many clock).trans_lt bill

#print axioms no_close_switches
end KiwiLean.R404.Triangular.GPSLocal
