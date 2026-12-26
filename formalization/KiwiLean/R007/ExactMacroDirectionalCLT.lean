import KiwiLean.R007.BoltzmannCLT
/-! Unnormalized mixed-sign Cramér–Wold directions for the terminal
geometric arrays.  No uniform lower bound on *directional variance* is
needed: zero-variance directions and singular joint covariances work
in the very same estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology

theorem finite_direction_error {d:ℕ}(p:Fin d→unitInterval)(w:Fin d→ℝ)
    {δ ε:ℝ}(dp:0<δ)(P:∀i,δ≤(p i:ℝ))(ep:0≤ε)(H:∀i,|w i|≤ε)
    (small:ε^2/(2*δ^2)≤1):
    ‖(∫z,phase (centeredStatistic p w z) ∂blockLaw p)-
      (exp (-(rowVariance p w)/2):ℂ)‖≤
    (d:ℝ)*ε^2*((4+exp 1)*(7/δ^3)*ε+(1/(2*δ^2))^2*ε^2):=by
  let V:=fun i:Fin d=>(w i)^2/2*geoVar (p i)
  have ws(i:Fin d):(w i)^2≤ε^2:=by
    simpa only[sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (H i) 2
  have vu(i:Fin d):V i≤ε^2/(2*δ^2):=by
    calc _≤ε^2/2*(1/δ^2):=mul_le_mul (div_le_div_of_nonneg_right (ws i) (by norm_num))
             (geoVar_upper _ dp (P i)) (geoVar_nonneg _) (by positivity)
         _=_:=by ring
  have hp(i:Fin d):p i≠0:=by
    intro e;have Z:=P i;rw [e] at Z;exact not_lt_of_ge Z dp
  have R:=geometric_row_error p hp w 1 (fun i=>by simpa only[one_mul] using (vu i).trans small)
  simp only [one_mul] at R
  change ‖_- (exp (-(∑i,V i)):ℂ)‖≤∑i,(_+ (V i)^2) at R
  have E:(∑i,V i)=rowVariance p w/2:=by
    unfold rowVariance;rw [sum_div]
    exact sum_congr rfl fun i _=>by dsimp[V];ring
  rw [E,←neg_div] at R
  apply R.trans
  let D:=(4+exp 1)*(7/δ^3)
  let Q:=(1/(2*δ^2))^2
  calc _≤∑_i:Fin d,(D*ε^3+Q*ε^4):=by
         apply sum_le_sum;intro i _
         apply add_le_add
         · have h3:7/(p i:ℝ)^3≤7/δ^3:=div_le_div_of_nonneg_left (by norm_num)
                     (by positivity) (pow_le_pow_left₀ dp.le (P i) 3)
           have h:=mul_le_mul (mul_le_mul_of_nonneg_left
             (pow_le_pow_left₀ (abs_nonneg _) (H i) 3) (by positivity:0≤4+exp 1))
             h3 (by positivity [(p i).property.1]) (by positivity)
           exact h.trans_eq (by dsimp[D];ring)
         · have B:=pow_le_pow_left₀ (show 0≤V i by dsimp[V];positivity [geoVar_nonneg (p i)]) (vu i) 2
           exact B.trans_eq (by dsimp[Q];ring)
       _=_:=by simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];dsimp[D,Q];ring

theorem diffuse_direction_char {d:ℕ→ℕ}(p:∀n,Fin (d n)→unitInterval)(w:∀n,Fin (d n)→ℝ)
    (ε:ℕ→ℝ){δ A v:ℝ}(dp:0<δ)(P:∀ᶠ n in atTop,∀i,δ≤(p n i:ℝ))
    (ep:∀n,0≤ε n)(H:∀ᶠ n in atTop,∀i,|w n i|≤ε n)(E:Tendsto ε atTop (𝓝 0))
    (mass:∀ᶠ n in atTop,(d n:ℝ)*(ε n)^2≤A)
    (V:Tendsto (fun n=>rowVariance (p n) (w n)) atTop (𝓝 v)):
    Tendsto (fun n=>∫z,phase (centeredStatistic (p n) (w n) z) ∂blockLaw (p n)) atTop
      (𝓝 (exp (-v/2):ℂ)):=by
  let f:=fun n=>∫z,phase (centeredStatistic (p n) (w n) z) ∂blockLaw (p n)
  let g:=fun n=>(exp (-rowVariance (p n) (w n)/2):ℂ)
  have gL:Tendsto g atTop (𝓝 (exp (-v/2):ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp (V.neg.div_const 2))
  have sl:Tendsto (fun n=>(ε n)^2/(2*δ^2)) atTop (𝓝 0):=by simpa using (E.pow 2).div_const (2*δ^2)
  have Z:Tendsto (fun n=>A*((4+exp 1)*(7/δ^3)*ε n+(1/(2*δ^2))^2*(ε n)^2)) atTop (𝓝 0):=by
    simpa only[zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using ((E.const_mul ((4+exp 1)*(7/δ^3))).add ((E.pow 2).const_mul ((1/(2*δ^2))^2))).const_mul A
  have L:Tendsto (fun n=>f n-g n) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ Z
    filter_upwards [P,H,mass,sl.eventually (Iic_mem_nhds zero_lt_one)] with n Pn Hn mn sn
    exact (finite_direction_error _ _ dp Pn (ep n) Hn sn).trans (mul_le_mul_of_nonneg_right mn (by positivity [ep n]))
  have J:=L.add gL
  simpa only[Pi.add_apply,sub_add_cancel,zero_add] using J

#print axioms finite_direction_error
#print axioms diffuse_direction_char
end KiwiLean.R007.BlockFourier.MacroBridge
