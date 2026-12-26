import KiwiLean.R007.MarkedChunkGaussian
import KiwiLean.R007.PhysicalChunkFourth
import KiwiLean.R007.BoltzChunkScales
/-! Genuine heterogeneous geometric blocks, with scale-independent
fourth moment and cubic replacement bounds after normalization.
The comparison never treats the geometric letters as identically
distributed and does not replace the rest of the marked noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033

def normalThird:ℝ:=∫z,|z|^3 ∂gaussianReal 0 1
theorem normalThird_nonneg:0≤normalThird:=integral_nonneg (fun _=>by positivity)
def cubicConstant:ℝ:=(7+normalThird)*(exp 1)^3
theorem cubicConstant_pos:0<cubicConstant:=by unfold cubicConstant;positivity [normalThird_nonneg]

theorem scaled_third_budget (h:ℕ→ℝ) (hp:∀j,0<h j) (s:ℝ) (sp:0<s) (d:ℕ) (H:∀i∈range d,h i≤1):
    thirdBudget (fun j=>expSuccess (h j) (hp j)) (fun j=>h j/s) d ≤
      (d:ℝ)*cubicConstant/s^3 := by
  let p:=fun j=>expSuccess (h j) (hp j)
  have f (i:ℕ) (hi:i∈range d):
      |h i/s|^3*(7/(p i:ℝ)^3)+(sqrt (letterVariance (p i) (h i/s):ℝ))^3*normalThird ≤
        cubicConstant/s^3 := by
    have B:=physical_letter_scales (h i) (hp i) (H i hi)
    have PP:0<(p i:ℝ):=geoP_pos _ (expSuccess_ne _ _)
    have hi₀:0≤h i/s:=div_nonneg (hp i).le sp.le
    have K:(h i/(p i:ℝ)/s)^3 ≤ (exp 1/s)^3:=pow_le_pow_left₀ (div_nonneg (div_nonneg (hp i).le PP.le) sp.le)
      (div_le_div_of_nonneg_right B.2.1 sp.le) 3
    have V:(letterVariance (p i) (h i/s):ℝ)=(letterVariance (p i) (h i):ℝ)/s^2:=by
      change (h i/s)^2*geoVar _=_;change (h i/s)^2*geoVar _=(h i)^2*geoVar _/s^2;ring
    have W:sqrt (letterVariance (p i) (h i/s):ℝ)≤exp 1/s:=by
      apply (Real.sqrt_le_iff).mpr;refine ⟨by positivity,?_⟩
      rw [V,div_pow];exact div_le_div_of_nonneg_right B.2.2.2 (sq_nonneg _)
    have T:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) W 3) normalThird_nonneg
    rw [abs_of_nonneg hi₀]
    calc
      _ = 7*(h i/(p i:ℝ)/s)^3+(sqrt (letterVariance (p i) (h i/s):ℝ))^3*normalThird :=by ring
      _ ≤ 7*(exp 1/s)^3+(exp 1/s)^3*normalThird:=add_le_add (by linarith only [K]) T
      _ = _ :=by unfold cubicConstant;ring
  have B:=sum_le_sum (s:=range d) f
  simp only [sum_const,card_range,nsmul_eq_mul] at B
  exact B.trans_eq (by ring)

theorem normalized_fourth (h:ℕ→ℝ) (hp:∀j,0<h j) {d:ℕ} (dp:0<d) (H:∀i∈range d,h i≤1):
    let V:=chunkVariance h hp d
    let p:=fun i=>expSuccess (h i) (hp i)
    (∫z,z^4 ∂geometricChunk p (fun i=>h i/sqrt V) d)≤25/(exp (-1))^2+3 := by
  intro V p
  have A:0<(d:ℝ):=by exact_mod_cast dp
  have A1:(1:ℝ)≤d:=by exact_mod_cast dp
  have B:(d:ℝ)*exp (-1)≤V:=(chunk_variance_bounds h hp d H).1
  have vp:0<V:=(mul_pos A (Real.exp_pos _)).trans_le B
  have J:=physical_geometric_fourth h hp (sqrt V) (Real.sqrt_pos.mpr vp) d
  have std:=chunk_variance_normalized h hp vp
  have S:(∑i:Fin d,(letterVariance (p i.val) (h i.val/sqrt V):ℝ)) =1:=by
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>(letterVariance (p j) (h j/sqrt V):ℝ))]
    exact_mod_cast std
  change (∫z,z^4 ∂geometricChunk p (fun i=>h i/sqrt V) d)≤(d:ℝ)*(25/(sqrt V)^4)+
    3*(∑i:Fin d,(letterVariance (p i.val) (h i.val/sqrt V):ℝ))^2 at J
  rw [S,one_pow,mul_one] at J
  have W:(sqrt V)^4=V^2:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt vp.le]
  have Z: (d:ℝ)*(exp (-1))^2≤V^2:=calc
    _ ≤ ((d:ℝ)*exp (-1))^2:=by nlinarith only [mul_le_mul_of_nonneg_right A1 (show 0≤(d:ℝ)*(exp (-1))^2 by positivity)]
    _ ≤ V^2:=pow_le_pow_left₀ (by positivity) B 2
  rw [W] at J
  have Z' : ((d:ℝ)*25)/V^2 ≤ 25/(exp (-1))^2:=by
    apply (div_le_div_iff₀ (sq_pos_of_pos vp) (sq_pos_of_pos (Real.exp_pos _))).mpr
    nlinarith only [Z]
  exact J.trans (add_le_add (show (d:ℝ)*(25/V^2)≤25/(exp (-1))^2 by simpa only [mul_div_assoc] using Z') (le_refl 3))

#print axioms scaled_third_budget
#print axioms normalized_fourth
end KiwiLean.R007.BlockFourier
