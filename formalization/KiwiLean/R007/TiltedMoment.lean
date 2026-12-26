import KiwiLean.R007.TiltedPrices

/-! # Quadratic cost of tilting a single contrast -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

private def layer (j : ℕ) := 8*((j:ℝ)^2+1)*exp (j+1)
private theorem layer_pos (j : ℕ) : 0 < layer j := by unfold layer; positivity

def momentCost := ∑' j : ℕ, layer j * exp (-(2*(j:ℝ))) * 2
theorem momentCost_nonneg : 0 ≤ momentCost :=
  tsum_nonneg fun j => by have := layer_pos j; positivity

private theorem series : Summable (fun j : ℕ => layer j * exp (-(2*(j:ℝ))) * 2) := by
  have he : ‖exp (-1)‖ < 1 := by rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]; norm_num
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 2 he).add
    (summable_geometric_of_norm_lt_one he)).mul_left (16*exp 1)
  apply h.congr
  intro j
  unfold layer
  rw [← exp_nat_mul,mul_assoc _ (exp _) (exp _),← exp_add,
    show (j:ℝ)+1 + -(2*j) = 1 + j*(-1:ℝ) by ring,exp_add]
  ring

private theorem quadratic (x : ℝ) : cosh x ≤ 1 + x^2 * exp |x| := by
  let t := |x|
  have ht := abs_nonneg x
  have hu : 1 - exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have he : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have hv : exp t - 1 ≤ t * exp t := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (exp_pos t).le,he]
  have ha : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hb := mul_le_mul hv hu ha (mul_nonneg ht (exp_pos _).le)
  rw [← Real.cosh_abs,Real.cosh_eq,← sq_abs]
  change (exp t + exp (-t))/2 ≤ 1 + t^2 * exp t
  nlinarith only [hb,he,mul_nonneg (sq_nonneg t) (exp_pos t).le]

private def marked (M : ℝ) (i j : ℕ) (u : DurfeeCode) :=
  yes (((2*j:ℕ):ℝ)*M ≤ weightX i u) + yes (((2*j:ℕ):ℝ)*M ≤ weightX i (flip u))
private theorem marked_nonneg (M : ℝ) (i j : ℕ) (u : DurfeeCode) :
    0 ≤ marked M i j u := add_nonneg (yes_nonneg _) (yes_nonneg _)

private theorem local_bound {M a : ℝ} (hm : 0 < M) (ha : |a| ≤ 1/2) (i : ℕ) (u : DurfeeCode) :
    let z := signal M i u
    let j := ⌊|z|/2⌋₊
    cosh (a*z) ≤ 1 + a^2 * (layer j * marked M i j u) := by
  intro z j
  have hj : 2*(j:ℝ) ≤ |z| := by linarith [show (j:ℝ) ≤ |z|/2 from Nat.floor_le (by positivity)]
  have hk : |z| ≤ 2*((j:ℝ)+1) := by linarith [show |z|/2 < (j:ℝ)+1 from Nat.lt_floor_add_one _]
  have h1 : 1 ≤ marked M i j u := by
    have H := hj
    unfold z signal at H
    rw [abs_div,abs_of_pos hm,le_div_iff₀ hm] at H
    have hX (v) : 0 ≤ weightX i v := by unfold weightX; positivity
    unfold marked
    push_cast
    rcases le_total (weightX i u) (weightX i (flip u)) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at H
      rw [yes_true (show 2*(j:ℝ)*M ≤ weightX i (flip u) by linarith [hX u])]
      exact le_add_of_nonneg_left (yes_nonneg _)
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at H
      rw [yes_true (show 2*(j:ℝ)*M ≤ weightX i u by linarith [hX (flip u)])]
      exact le_add_of_nonneg_right (yes_nonneg _)
  apply (quadratic _).trans
  rw [mul_pow,mul_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  apply le_trans _ (le_mul_of_one_le_right (layer_pos j).le h1)
  unfold layer
  apply mul_le_mul _ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · nlinarith only [sq_abs z,pow_le_pow_left₀ (abs_nonneg z) hk 2,sq_nonneg ((j:ℝ)-1)]
  rw [abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg z),hk]

theorem paid_cosh {M P : ℝ} {F : DurfeeCode → ℝ} (h : Paid M P F)
    {i : ℕ} (hi : Ignores i F) {a : ℝ} (ha : |a| ≤ 1/2) :
    Paid M (P * exp (momentCost*a^2)) (fun u => F u * cosh (a*signal M i u)) := by
  have hp := h.pp
  refine ⟨h.mp,by positivity,fun u => mul_nonneg (h.pos _) (cosh_pos _).le,?_,?_⟩
  · intro u; rw [h.symm,signal_flip,mul_neg,cosh_neg]
  intro n
  let S := univ.image (fun u : atArea n => ⌊|signal M i u.val|/2⌋₊)
  let g (j : ℕ) (u : atArea n) := layer j * (F u.val * marked M i j u.val)
  have hg (j u) : 0 ≤ g j u := mul_nonneg (layer_pos j).le
    (mul_nonneg (h.pos _) (marked_nonneg ..))
  let B := P * exp (n/M)
  have hb : 0 ≤ B := by unfold B; positivity
  have he (u : atArea n) : F u.val * cosh (a * signal M i u.val) ≤
      F u.val + a^2 * ∑ j ∈ S, g j u := by
    have ht := mul_le_mul_of_nonneg_left (local_bound h.mp ha i u.val) (h.pos u.val)
    apply ht.trans
    have hx := single_le_sum (f:=fun j => g j u) (fun j _ => hg j u)
      (show ⌊|signal M i u.val|/2⌋₊ ∈ S from mem_image_of_mem _ (mem_univ u))
    unfold g at *
    linear_combination a^2 * hx
  have step (j : ℕ) : (∑ u, g j u) ≤ (layer j * exp (-(2*(j:ℝ))) * 2) * B := by
    have hu := weighted_tail h hi n (2*j)
    push_cast at hu
    let f (u : atArea n) := F u.val * yes (2*(j:ℝ)*M ≤ weightX i u.val)
    have hflip (u : atArea n) :
        F u.val * yes (2*(j:ℝ)*M ≤ weightX i (flip u.val)) = f (flipAt n u) := by
      change _ = F (flip u.val) * _
      rw [h.symm]
      rfl
    unfold g marked
    push_cast
    simp only [← mul_sum _ _ (layer j),mul_add (F _),sum_add_distrib,hflip,Equiv.sum_comp (flipAt n) f]
    unfold f B
    have hl := layer_pos j
    linear_combination 2 * layer j * hu
  unfold charge
  apply (sum_le_sum (s:=univ) (fun u _ => he u)).trans
  rw [sum_add_distrib,← mul_sum,sum_comm (f:=fun u j => g j u)]
  have hs := sum_le_sum (s:=S) (fun j _ => step j)
  rw [← sum_mul] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_right
    (series.sum_le_tsum S (fun j _ => by have := layer_pos j; positivity)) hb)
  change _ ≤ momentCost * B at ht
  have hu : charge n F ≤ B := h.price _
  apply (add_le_add hu (mul_le_mul_of_nonneg_left ht (sq_nonneg a))).trans
  have hw := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (momentCost*a^2)) hb
  unfold B at *
  linear_combination hw

#print axioms paid_cosh
end KiwiLean.R007.Switch.Pressure
