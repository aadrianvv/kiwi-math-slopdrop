import KiwiLean.R007.GeometricLetters
import KiwiLean.R007.ExponentialRounding
/-! Variance and cubic price scale on an actual heterogeneous geometric
chunk with physical widths in (0,1]. All constants are independent
of a width tending to zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real

theorem physical_letter_scales (h:ℝ) (hp:0<h) (h1:h≤1):
    let p:=expSuccess h hp
    1≤h/(p:ℝ) ∧ h/(p:ℝ)≤exp 1 ∧ exp (-1)≤(letterVariance p h:ℝ) ∧
      (letterVariance p h:ℝ)≤(exp 1)^2 := by
  intro p
  have P:0<(p:ℝ):=geoP_pos p (expSuccess_ne _ _)
  have ph:(p:ℝ)=1-exp (-h):=rfl
  have hp0:(p:ℝ)≤h:=by rw [ph];linarith only [Real.add_one_le_exp (-h)]
  have low:1≤h/(p:ℝ):=(one_le_div P).mpr hp0
  have hp':h≤exp h*(p:ℝ):=by
    rw [ph,mul_sub,mul_one,←Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith only [Real.add_one_le_exp h]
  have hi:h/(p:ℝ)≤exp 1:=((div_le_iff₀ P).mpr hp').trans (Real.exp_le_exp.mpr h1)
  have var:(letterVariance p h:ℝ)=(h/(p:ℝ))^2*(1-(p:ℝ)):=by
    change h^2*((1-(p:ℝ))/(p:ℝ)^2)=_;ring
  have br:exp (-1)≤1-(p:ℝ):=by rw [ph,sub_sub_cancel];exact Real.exp_le_exp.mpr (neg_le_neg h1)
  have C:1≤(h/(p:ℝ))^2:=by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) low 2
  rw [var]
  exact ⟨low,hi,br.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right C ((Real.exp_pos _).le.trans br)),
    (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ p.property.1)).trans
      (pow_le_pow_left₀ (div_nonneg hp.le P.le) hi 2)⟩

def chunkVariance (h:ℕ→ℝ) (hp:∀j,0<h j) (d:ℕ):ℝ:=
  ∑i∈range d,(letterVariance (expSuccess (h i) (hp i)) (h i):ℝ)
theorem chunk_variance_bounds (h:ℕ→ℝ) (hp:∀j,0<h j) (d:ℕ) (H:∀i∈range d,h i≤1):
    (d:ℝ)*exp (-1)≤chunkVariance h hp d ∧ chunkVariance h hp d≤(d:ℝ)*(exp 1)^2 := by
  have A:=sum_le_sum (s:=range d) fun i hi=>(physical_letter_scales (h i) (hp i) (H i hi)).2.2.1
  have B:=sum_le_sum (s:=range d) fun i hi=>(physical_letter_scales (h i) (hp i) (H i hi)).2.2.2
  simpa only [sum_const,card_range,nsmul_eq_mul,chunkVariance] using And.intro A B
theorem chunk_variance_normalized (h:ℕ→ℝ) (hp:∀j,0<h j) {d:ℕ} (H:0<chunkVariance h hp d):
    ∑i∈range d,letterVariance (expSuccess (h i) (hp i)) (h i/sqrt (chunkVariance h hp d))=1 := by
  let V:=chunkVariance h hp d;have V0:0<V:=H
  apply NNReal.coe_injective
  push_cast
  have E(i:ℕ): (letterVariance (expSuccess (h i) (hp i)) (h i/sqrt V):ℝ)=
      (letterVariance (expSuccess (h i) (hp i)) (h i):ℝ)/V:=by
    change (h i/sqrt V)^2*geoVar _=(h i)^2*geoVar _/V
    rw [div_pow,Real.sq_sqrt V0.le];ring
  change (∑i∈range d,(letterVariance (expSuccess (h i) (hp i)) (h i/sqrt V):ℝ))=1
  simp_rw [E];rw [←Finset.sum_div];exact div_self V0.ne'
#print axioms physical_letter_scales
#print axioms chunk_variance_normalized
end KiwiLean.R007.BlockFourier
