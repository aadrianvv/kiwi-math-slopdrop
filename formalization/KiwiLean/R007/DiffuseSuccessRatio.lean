import KiwiLean.R007.BoltzmannCLT
/-! Variance-normalized geometric CLT without a lower bound on
success probabilities. The natural Lindeberg scale is |w_i|/p_i,
which remains small at the singular left end of a full Durfee wing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

theorem ratio_normal_error {d:ℕ} (p:Fin d→unitInterval) (hp:∀i,p i≠0) (w:Fin d→ℝ) (t:ℝ)
    {ρ ε:ℝ} (hρ:0<ρ) (hr:∀i,ρ≤1-(p i:ℝ)) (he:0≤ε) (hw:∀i, |w i|/(p i:ℝ) ≤ ε)
    (hV:rowVariance p w=1) (hes:t^2/2*ε^2≤1) :
    ‖(∫x,phase (t*centeredStatistic p w x) ∂blockLaw p)-(Real.exp (-(t^2/2)):ℂ)‖ ≤
      ((4+Real.exp 1)*7*|t|^3*ε+(t^2/2)^2*ε^2)/ρ := by
  let x(i:Fin d):ℝ:=|w i|/(p i:ℝ)
  let C:=t^2/2
  let V(i:Fin d):ℝ:=(t*w i)^2/2*geoVar (p i)
  have x0 i:0≤x i:=div_nonneg (abs_nonneg _) (p i).property.1
  have E i:w i^2*geoVar (p i)= x i^2*(1-(p i:ℝ)):=by
    dsimp [geoVar,x];rw [div_pow,sq_abs];ring
  have VE i: V i=C*(x i)^2*(1-(p i:ℝ)) := by
    calc _=C*(w i^2*geoVar (p i)):=by dsimp [V,C];ring
         _=_:=by rw [E];ring
  have V0 i:0≤V i:=by dsimp [V];positivity [geoVar_nonneg (p i)]
  have up i:V i≤C*x i^2:= by
    rw [VE];exact mul_le_of_le_one_right (by dsimp [C];positivity) (sub_le_self 1 (p i).property.1)
  have xs i:x i^2≤ε^2:=pow_le_pow_left₀ (x0 i) (hw i) _
  have small i:V i≤1:=(up i).trans ((mul_le_mul_of_nonneg_left (xs i) (by dsimp [C];positivity)).trans hes)
  have Vsum:(∑i,V i)=C:=by
    calc _ = ∑i,C*(w i^2*geoVar (p i)) := sum_congr rfl fun i _=>by dsimp [V,C];ring
         _ = _ := by rw [←mul_sum,←rowVariance,hV,mul_one]
  have en:(∑i,(x i)^2)≤1/ρ:=by
    apply (le_div_iff₀ hρ).mpr
    rw [sum_mul,←hV];unfold rowVariance
    exact sum_le_sum fun i _=>(mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)).trans_eq (E i).symm
  have cub(i:Fin d): (4+Real.exp 1)*|t*w i|^3*(7/(p i:ℝ)^3)=
      (4+Real.exp 1)*7*|t|^3*(x i*(x i)^2):=by
    dsimp [x];rw [abs_mul,mul_pow];ring
  have quad i: (V i)^2≤C^2*ε^2*(x i)^2:=by
    apply (pow_le_pow_left₀ (V0 i) (up i) 2).trans
    calc (C*x i^2)^2=C^2*x i^2*x i^2:=by ring
         _ ≤ _ :=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (xs i) (sq_nonneg _)) (sq_nonneg _)
  let A := (4+Real.exp 1)*7*|t|^3*ε+C^2*ε^2
  have A0:0≤A:=by dsimp [A];positivity
  have P:=geometric_row_error p hp w t small
  change ‖_- (Real.exp (-(∑i,V i)):ℂ)‖ ≤ ∑i,(_+(V i)^2) at P
  rw [Vsum] at P
  refine P.trans ?_
  calc
    _ ≤ ∑i,A*(x i)^2 := by
      apply sum_le_sum;intro i _
      rw [cub]
      have B:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw i) (sq_nonneg (x i))) (by positivity : 0≤(4+Real.exp 1)*7*|t|^3)
      change _*(x i*(x i)^2)≤_* (ε*(x i)^2) at B
      dsimp only [A]
      linarith only [B,quad i]
    _ = A*∑i,x i^2 := (mul_sum ..).symm
    _ ≤ A*(1/ρ) := mul_le_mul_of_nonneg_left en A0
    _ = _ := by dsimp [A,C];ring

theorem diffuse_ratio_clt {d:ℕ→ℕ} (p:∀j,Fin (d j)→unitInterval) (hp:∀j i,p j i≠0)
    (w:∀j,Fin (d j)→ℝ) (ε:ℕ→ℝ) {ρ:ℝ} (hρ:0<ρ) (hr:∀j i,ρ≤1-(p j i:ℝ))
    (he:∀j,0≤ε j) (hw:∀j i, |w j i|/(p j i:ℝ)≤ε j) (hl:Tendsto ε atTop (𝓝 0))
    (hV:∀j,rowVariance (p j) (w j)=1) (t:ℝ) :
    Tendsto (fun j=>∫x,phase (t*centeredStatistic (p j) (w j) x) ∂blockLaw (p j))
      atTop (𝓝 (Real.exp (-(t^2/2)):ℂ)) := by
  let A:=(4+Real.exp 1)*7*|t|^3
  let B:=t^2/2
  have lim1:Tendsto (fun j=>B*(ε j)^2) atTop (𝓝 0):=by simpa using (hl.pow 2).const_mul B
  have lim2:Tendsto (fun j=>(A*ε j+B^2*(ε j)^2)/ρ) atTop (𝓝 0):=by
    simpa using ((hl.const_mul A).add ((hl.pow 2).const_mul (B^2))).div_const ρ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _)
    ((lim1.eventually (Iic_mem_nhds zero_lt_one)).mono fun j h=>ratio_normal_error (p j) (hp j) (w j) t hρ (hr j) (he j) (hw j) (hV j) h) lim2

#print axioms diffuse_ratio_clt
end KiwiLean.R007.BlockFourier
