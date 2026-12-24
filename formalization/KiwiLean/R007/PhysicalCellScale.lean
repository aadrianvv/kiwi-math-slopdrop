import KiwiLean.R007.BoltzChunkScales
/-! Use a piecewise-constant Brownian integrand, not a smoothed
cell surrogate: each literal Gaussian cell has *exactly* its
corresponding geometric-letter variance. Its perturbation from unit
variance has a uniform linear bound, enough after dyadic summation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real
def cellSD (h:ℝ):ℝ:=h/(1-exp (-h))*exp (-h/2)
theorem cell_sd_positive {h:ℝ} (p:0<h):0<cellSD h:=by
  unfold cellSD
  exact mul_pos (div_pos p (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p)))) (Real.exp_pos _)
theorem exact_cell_variance {h:ℝ} (hp:0<h):
    (letterVariance (expSuccess h hp) h:ℝ)=cellSD h^2:=by
  have E:exp (-h/2)^2=exp (-h):=by
    rw [sq,←Real.exp_add];congr 1;ring
  change h^2*((1-(1-exp (-h)))/(1-exp (-h))^2)=(h/(1-exp (-h))*exp (-h/2))^2
  rw [sub_sub_cancel,mul_pow,div_pow,E];ring

theorem cell_sandwich {h:ℝ} (hp:0<h):exp (-h/2)≤cellSD h ∧ cellSD h≤exp (h/2) :=by
  let p:=1-exp (-h)
  have P:0<p:=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
  have a:p≤h:=by dsimp [p];linarith only [Real.add_one_le_exp (-h)]
  have b:h≤exp h*p:=by
    dsimp [p];rw [mul_sub,mul_one,←Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith only [Real.add_one_le_exp h]
  have A:1≤h/p:=(one_le_div P).mpr a
  have B:h/p≤exp h:=(div_le_iff₀ P).mpr b
  change _≤h/p*exp (-h/2) ∧ h/p*exp (-h/2)≤_
  constructor
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right A (Real.exp_pos _).le
  · refine (mul_le_mul_of_nonneg_right B (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add];congr 1;ring

theorem cell_sd_cost {h:ℝ} (hp:0<h) (h1:h≤1):|cellSD h-1|≤h:=by
  obtain ⟨A,B⟩:=cell_sandwich hp
  have E:=Real.abs_exp_sub_one_le (x:=h/2) (by rw [abs_of_pos (by positivity)];linarith)
  rw [abs_of_pos (by positivity:h/2>0)] at E
  have lower:=Real.add_one_le_exp (-h/2)
  exact abs_le.mpr ⟨by linarith only [A,lower,hp],by linarith only [B,(le_abs_self (exp (h/2)-1)).trans E]⟩

theorem chunk_variance_is_exact (h:ℕ→ℝ) (hp:∀j,0<h j) (d:ℕ):
    chunkVariance h hp d=∑i∈range d,cellSD (h i)^2:=by
  exact sum_congr rfl fun i _=>exact_cell_variance (hp i)
#print axioms cell_sd_cost
#print axioms chunk_variance_is_exact
end KiwiLean.R007.BlockFourier
