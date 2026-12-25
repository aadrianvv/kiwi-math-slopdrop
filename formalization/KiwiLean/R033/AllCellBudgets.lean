import KiwiLean.R033.DyadicPhysicalPrices
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

theorem all_cell_budgets (γ M:ℝ)(m0:0≤M):
    ∃A:ℝ,0<A ∧ ∀i:ℕ, sqrt (2*(2:ℝ)^i*M)≤A*((2:ℝ)^i/((i:ℝ)+1)^γ):=by
  let w:=fun i:ℕ=>(2:ℝ)^i/((i:ℝ)+1)^γ
  let cost:=fun (i:ℕ)(_u:Unit)=>sqrt (2*(2:ℝ)^i*M)
  have wp (i:ℕ):0<w i:=div_pos (by positivity) (rpow_pos_of_pos (by positivity) _)
  have E:∀ᶠi:ℕ in atTop,∃u:Unit,True ∧ cost i u≤(1+sqrt (2*M))*w i:=by
    filter_upwards [log_smaller_than_root_N γ] with i h
    refine ⟨(),trivial,?_⟩
    have j:=dyadic_cell_price (N:=(2:ℝ)^i) (S:=((i:ℝ)+1)^γ) (by positivity) (rpow_pos_of_pos (by positivity) _) m0 h
    exact (by simpa only [cost,w,mul_div_assoc] using j : cost i ()≤sqrt (2*M)*w i).trans
      (mul_le_mul_of_nonneg_right (by linarith: sqrt (2*M)≤1+sqrt (2*M)) (wp i).le)
  obtain ⟨N,hN⟩:=eventually_atTop.1 E
  let r:=fun i:ℕ=>|cost i ()/w i|
  let K:=∑i∈range N,r i
  have K0:0≤K:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  let A:=1+sqrt (2*M)+K
  refine ⟨A,by dsimp only [A];positivity,?_⟩
  intro i
  by_cases hi : N ≤ i
  · obtain ⟨u,_,h⟩:=hN i hi
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp only [A];linarith only [K0]) (wp i).le)
  · have R:r i≤K:=Finset.single_le_sum (f:=r) (fun j _=>abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge hi))
    have L:cost i ()/w i≤K:=(le_abs_self _).trans R
    exact ((div_le_iff₀ (wp i)).mp L).trans (mul_le_mul_of_nonneg_right (by dsimp only [A];have:=Real.sqrt_nonneg (2*M);linarith only [this]) (wp i).le)
#print axioms all_cell_budgets
end KiwiLean.R033
