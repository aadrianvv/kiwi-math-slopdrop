import KiwiLean.R033.ParityEdgeCLT

/-! The two cap signs arise from the same head/tail data. An exact parity
split supplies a product event with positive limiting probability; a
variance-only Taylor envelope controls both continuous caps. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal ProbabilityTheory Topology
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {a:ℕ→Ω→ℝ}

theorem split_parity_sum (m:ℕ) (u:ℕ→ℝ):
    ∑i∈range (2*m+1),u i =
    (∑i∈range (m+1),u (2*i))+(∑i∈range m,u (2*i+1)) := by
  induction m with
  | zero=>simp
  | succ m hp=>
    rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,
      sum_range_succ u (2*m+1+1),sum_range_succ u (2*m+1),hp,
      sum_range_succ (fun i=>u (2*i)) (m+1),sum_range_succ (fun i=>u (2*i+1)) m]
    rw [show 2*(m+1)=2*m+1+1 by omega]
    ring

theorem parity_margin (m:ℕ) (hm:0<m) (u:ℕ→ℝ)
    (E:standardizedSum (m+1) (fun j=>u (evenIndex j))∈evenPass)
    (O:standardizedSum m (fun j=>u (oddIndex j))∈oddPass):
    sqrt ((2*m:ℕ)+1) < (kac (2*m+1) u).eval 1 ∧
    sqrt ((2*m:ℕ)+1) < (kac (2*m+1) u).eval (-1) := by
  let U:=∑i∈range (m+1),u (2*i)
  let W:=∑i∈range m,u (2*i+1)
  have he:2 < (sqrt (m+1:ℕ))⁻¹*U:=E
  have ho:-(1/2) < (sqrt m)⁻¹*W ∧ (sqrt m)⁻¹*W < 1/2:=O
  have hs:sqrt (m:ℝ)>0:=by positivity
  have hp:sqrt ((m:ℝ)+1)>0:=by positivity
  rw [Nat.cast_add_one,inv_mul_eq_div,lt_div_iff₀ hp] at he
  rw [inv_mul_eq_div,lt_div_iff₀ hs,div_lt_iff₀ hs] at ho
  have e1:(kac (2*m+1) u).eval 1=U+W:=by simp [kac_eval,split_parity_sum,U,W]
  have e2:(kac (2*m+1) u).eval (-1)=U-W:=by
    rw [kac_eval,split_parity_sum]
    simp [pow_succ,pow_mul,U,W,sub_eq_add_neg]
  have comp:sqrt (m:ℝ)≤sqrt ((m:ℝ)+1):=sqrt_le_sqrt (by linarith)
  have scale:sqrt ((2*m:ℕ)+1) ≤ 3/2*sqrt ((m:ℝ)+1):=by
    push_cast
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    nlinarith
  rw [e1,e2]
  constructor <;> linarith

def altValues (u:ℕ→ℝ) (i:ℕ):ℝ:=(-1)^i*u i
def altCoeffs (a:ℕ→Ω→ℝ) (i:ℕ) (ω:Ω):ℝ:=altValues (fun j=>a j ω) i

theorem alt_eval (u:ℕ→ℝ) (d:ℕ) (x:ℝ):
    (kac d (altValues u)).eval x=(kac d u).eval (-x) := by
  rw [kac_eval,kac_eval]
  apply sum_congr rfl;intro i hi
  rw [show -x=(-1)*x by ring,mul_pow,altValues];ring

theorem cap_markov (n:ℕ) {r:ℝ} (hr:0≤r) (hc:r*n<1)
    (ind:iIndepFun a μ) (H:∀j,MemLp (a j) 2 μ) (M:∀j,μ[a j]=0) (V:∀j,Var[a j;μ]=1) :
    μ.real {ω|sqrt ((n:ℝ)+1)≤capError n r (fun j=>a j ω)} ≤ r*n/(1-r*n) := by
  let Y:Ω→ℝ:=fun ω=>capError n r (fun j=>a j ω)
  let s:=sqrt ((n:ℝ)+1)
  let B:Set Ω:={ω|s≤Y ω}
  have hs:0<s:=by dsimp [s];positivity
  have mk:=mul_meas_ge_le_integral_of_nonneg (f:=Y)
    (ae_of_all _ fun ω=>capError_nonneg n hr _) (capError_integrable n r H) s
  have h:s*μ.real B ≤ s*(r*n)/(1-r*n):=mk.trans (capError_mean n hr hc ind H M V)
  change μ.real B ≤ _
  apply (le_div_iff₀ (sub_pos.mpr hc)).2
  have u:=(le_div_iff₀ (sub_pos.mpr hc)).1 h
  apply le_of_mul_le_mul_left (a:=s) _ hs
  nlinarith only [u]

theorem sign_from_cap (n:ℕ) (u:ℕ→ℝ) {r x:ℝ} (hx:|x-1|≤r)
    (he:sqrt ((n:ℝ)+1)<(kac (n+1) u).eval 1)
    (hh:capError n r u<sqrt ((n:ℝ)+1)):0<(kac (n+1) u).eval x := by
  have e:=kac_endpoint_oscillation n u hx
  rw [show 1+(x-1)=x by ring] at e
  linarith [(abs_le.mp e).1]

def bothCaps (n:ℕ) (r:ℝ) (a:ℕ→Ω→ℝ):Set Ω :=
  {ω| ∀ x:ℝ, |x-1|≤r ∨ |x+1|≤r → 0<(kac (n+1) (fun j=>a j ω)).eval x}

theorem two_caps_probability (m:ℕ) (hm:0<m) {r:ℝ} (hr:0≤r) (hc:r*(2*m:ℕ)<1)
    (ind:iIndepFun a μ) (H:∀j,MemLp (a j) 2 μ) (M:∀j,μ[a j]=0) (V:∀j,Var[a j;μ]=1) :
    μ.real {ω|parSum evenIndex (m+1) ω a∈evenPass ∧ parSum oddIndex m ω a∈oddPass} -
    2*(r*(2*m:ℕ)/(1-r*(2*m:ℕ))) ≤ μ.real (bothCaps (2*m) r a) := by
  let n:=2*m
  let b:=altCoeffs a
  have Vb:∀i,Var[b i;μ]=1:=by
    intro i
    change Var[fun ω=>(-1:ℝ)^i*a i ω;μ]=1
    rw [variance_const_mul,V,mul_one,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have Mb:∀i,μ[b i]=0:=by
    intro i;change (∫ω,(-1:ℝ)^i*a i ω ∂μ)=0;rw [integral_const_mul,M,mul_zero]
  have Ib:iIndepFun b μ:=ind.comp (fun i x=>(-1:ℝ)^i*x) (fun _=>measurable_const.mul measurable_id)
  have Hb:∀i,MemLp (b i) 2 μ:=fun i=>(H i).const_mul _
  let Bad (g:ℕ→Ω→ℝ):Set Ω:={ω|sqrt ((n:ℝ)+1)≤capError n r (fun j=>g j ω)}
  let E:Set Ω:={ω|parSum evenIndex (m+1) ω a∈evenPass ∧ parSum oddIndex m ω a∈oddPass}
  have I:E⊆bothCaps n r a ∪ (Bad a ∪ Bad b):=by
    intro ω he
    by_cases h:ω∈Bad a ∪ Bad b
    · exact Or.inr h
    · left;intro x hx
      have ha:capError n r (fun j=>a j ω)<sqrt ((n:ℝ)+1):=lt_of_not_ge (fun z=>h (Or.inl z))
      have hb:capError n r (fun j=>b j ω)<sqrt ((n:ℝ)+1):=lt_of_not_ge (fun z=>h (Or.inr z))
      have e:=parity_margin m hm (fun j=>a j ω) he.1 he.2
      rcases hx with hpos|hneg
      · exact sign_from_cap n _ hpos e.1 ha
      · have bl:(kac (n+1) (fun j=>b j ω)).eval 1=(kac (n+1) (fun j=>a j ω)).eval (-1):=alt_eval _ _ _
        have xx:|-x-1|≤r:=by simpa only [show -x-1=-(x+1) by ring,abs_neg] using hneg
        have J:=sign_from_cap n _ xx (bl.symm ▸ e.2) hb
        change 0<(kac (n+1) (altValues (fun j=>a j ω))).eval (-x) at J
        rwa [alt_eval,neg_neg] at J
  have mm: μ.real E ≤ μ.real (bothCaps n r a)+ (μ.real (Bad a)+μ.real (Bad b)):=
    (measureReal_mono I).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
  have J:μ.real (Bad a)≤r*n/(1-r*n):=cap_markov n hr hc ind H M V
  have K:μ.real (Bad b)≤r*n/(1-r*n):=cap_markov n hr hc Ib Hb Mb Vb
  change μ.real E - 2*(_ / _) ≤ _
  linarith

theorem iid_positive_both_caps (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (ma:∀j,Measurable (a j)) (H:∀j,MemLp (a j) 2 μ) (M:∀j,μ[a j]=0) (V:∀j,Var[a j;μ]=1) :
    ∀ᶠ m:ℕ in atTop, parityMass/4 ≤
      μ.real (bothCaps (2*m) ((parityMass/16)/((2*m:ℕ)+1)) a) := by
  have p:=parityMass_pos
  have u:parityMass≤1:=by
    exact (mul_le_mul (measureReal_le_one (μ:=gaussianReal 0 1)) (measureReal_le_one (μ:=gaussianReal 0 1))
      measureReal_nonneg zero_le_one).trans_eq (one_mul _)
  have T:=(parity_screen_limit ind iid ma M V).eventually (lt_mem_nhds (show parityMass/2<parityMass by linarith))
  filter_upwards [T,eventually_gt_atTop 0] with m he hm
  let n:=2*m
  let r:ℝ:=(parityMass/16)/((n:ℝ)+1)
  have hr:0≤r:=by dsimp [r];positivity
  have ez:r*((n:ℝ)+1)=parityMass/16:=div_mul_cancel₀ _ (by positivity)
  have bz:r*n≤parityMass/16:=by nlinarith
  have cz:r*n<1:=by linarith
  have cmp:=two_caps_probability m hm hr cz ind H M V
  have cost:2*(r*n/(1-r*n))≤parityMass/4:=by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (sub_pos.mpr cz)).2
    nlinarith [mul_nonneg p.le (show 0≤1/2-r*n by linarith)]
  change parityMass/2 < μ.real {ω|parSum evenIndex (m+1) ω a∈evenPass ∧ parSum oddIndex m ω a∈oddPass} at he
  linarith

#print axioms iid_positive_both_caps
end KiwiLean.R033
