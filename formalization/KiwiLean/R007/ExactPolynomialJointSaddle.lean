import KiwiLean.R007.ExactSideGaussianEnvelope
import KiwiLean.R007.ExactWeightedPairMixture
/-! Product-Gaussian summation of a polynomially growing common-side
kernel on the genuine integer Durfee grid. Arbitrary joint dependence
between the coordinates of the observable is permitted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

theorem loc_cell_le {M:ℝ}(p:0<M)(big:1≤M){x:ℝ}(inside:0≤x+b*sqrt M):
    |loc M (indexedSide M x)|≤|x|+1:=by
  let s:=sqrt M
  let d:=indexedSide M x
  have sp:0<s:=Real.sqrt_pos.mpr p
  have sq:s^2=M:=Real.sq_sqrt p.le
  have S:1≤s:=(Real.le_sqrt (by norm_num) p.le).mpr (by simpa only[one_pow] using big)
  let y:=(x+b*s)*s
  have h1:(d:ℝ)≤y:=Nat.floor_le (mul_nonneg inside sp.le)
  have h2:y<(d:ℝ)+1:=Nat.lt_floor_add_one _
  have E:loc M d-x=((d:ℝ)-y)/s:=by
    change ((d:ℝ)-M*b)/s-x=((d:ℝ)-(x+b*s)*s)/s
    rw [←sq];field_simp [sp.ne'];ring
  have D:|loc M d-x|≤1:=by
    rw [E,abs_div,abs_of_pos sp,div_le_one sp]
    exact abs_le.mpr ⟨by linarith only[h2,S],by linarith only[h1,S]⟩
  change |loc M d|≤_
  simpa only[sub_add_cancel] using (abs_add_le (loc M d-x) x).trans (by linarith only[D]:|loc M d-x|+|x|≤|x|+1)

def polyFee(k:ℕ):ℝ:=exp (2*(k:ℝ)+4*(k:ℝ)^2)
theorem absorb_mesh_power(k:ℕ)(x:ℝ):
    exp (-(1/8:ℝ)*x^2)*(2+|x|)^k≤polyFee k*exp (-(1/16:ℝ)*x^2):=by
  have R:(2+|x|)^k≤exp ((k:ℝ)*(2+|x|)):=by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only[Real.add_one_le_exp (2+|x|)]) k
  apply (mul_le_mul_of_nonneg_left R (exp_pos _).le).trans
  unfold polyFee;rw [←exp_add,←exp_add,exp_le_exp]
  nlinarith only[sq_nonneg (|x|-8*(k:ℝ)),sq_abs x]

theorem atom_weight_domination {M:ℝ}(p:0<M)(big:1≤M){C:ℝ}(cp:0≤C)
    (bound:∀x:ℝ,dequantized M p x≤C*exp (-(1/8:ℝ)*x^2))(k:ℕ)(x:ℝ):
    dequantized M p x*(1+|loc M (indexedSide M x)|)^k≤(C*polyFee k)*exp (-(1/16:ℝ)*x^2):=by
  by_cases inside:0≤x+b*sqrt M
  · have L:=loc_cell_le p big inside
    have H:(1+|loc M (indexedSide M x)|)^k≤(2+|x|)^k:=
      pow_le_pow_left₀ (by positivity) (by linarith only[L]) k
    calc _≤(C*exp (-(1/8:ℝ)*x^2))*(2+|x|)^k:=
               mul_le_mul (bound x) H (by positivity) (mul_nonneg cp (exp_pos _).le)
         _ = C*(exp (-(1/8:ℝ)*x^2)*(2+|x|)^k):=by ring
         _≤C*(polyFee k*exp (-(1/16:ℝ)*x^2)):=mul_le_mul_of_nonneg_left (absorb_mesh_power k x) cp
         _=_:=by ring
  · unfold dequantized
    rw [indicator_of_notMem (show x+b*sqrt M∉Ici (0:ℝ) from inside),zero_mul]
    exact mul_nonneg (mul_nonneg cp (exp_pos _).le) (exp_pos _).le

theorem polynomial_joint_saddle (F:ℕ→ℕ→ℕ→ℝ)(f:ℝ→ℝ→ℝ)(non:∀n d e,0≤F n d e)
    (finite:∀n,∃ B:ℝ,∀d e,F n d e≤B)(k:ℕ){K:ℝ}(Kp:0≤K)
    (poly:∀ᶠ n in atTop,∀d e,F n d e≤K*(1+|loc (temperature n) d|)^k*(1+|loc (temperature n) e|)^k)
    (test:∀x y:ℝ,Tendsto (fun n=>F n (indexedSide (temperature n) x)
        (indexedSide (temperature n) y)) atTop (𝓝 (f x y))):
    Tendsto (fun n=>∑'d:ℕ,(sideLaw (originalTilt n)).real {d}*
       ∑'e:ℕ,(sideLaw (originalTilt n)).real {e}*F n d e) atTop
      (𝓝 (∫z:ℝ×ℝ,sideDensity z.1*(sideDensity z.2*f z.1 z.2) ∂(volume.prod volume))):=by
  obtain ⟨C,cp,cb⟩:=side_density_global_bound temperature_pos temperature_large
  let A:=fun x:ℝ=>(C*polyFee k)*exp (-(1/16:ℝ)*x^2)
  have I:Integrable A:=(integrable_exp_neg_mul_sq (show 0<(1/16:ℝ) by norm_num)).const_mul _
  apply joint_weighted_saddle F f non finite (fun z=>K*(A z.1*A z.2)) ((I.mul_prod I).const_mul _) _ test
  filter_upwards [poly,cb,temperature_large.eventually_ge_atTop 1] with n hn cn h1 z
  let D:=fun x=>dequantized (temperature n) (temperature_pos n) x
  let v:=fun x:ℝ=>(1+|loc (temperature n) (indexedSide (temperature n) x)|)^k
  have S(x:ℝ):D x*v x≤A x:=atom_weight_domination (temperature_pos n) h1 cp.le cn k x
  have D0(x:ℝ):0≤D x:=dequantized_nonneg _ _
  have V0(x:ℝ):0≤v x:=by dsimp[v];positivity
  have A0(x:ℝ):0≤A x:=by dsimp[A,polyFee];positivity
  change D z.1*(D z.2*F n _ _)≤_
  calc _≤ D z.1*(D z.2*(K*v z.1*v z.2)):=
             mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn _ _) (D0 _)) (D0 _)
       _=K*((D z.1*v z.1)*(D z.2*v z.2)):=by ring
       _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul (S _) (S _) (mul_nonneg (D0 _) (V0 _)) (A0 _)) Kp

#print axioms polynomial_joint_saddle
end KiwiLean.R007.SideCLT
