import KiwiLean.P5e.HeatGauge

/-! A cooling price deletes the first ticks from the resolvent. With
one fewer tick left after the next increment this still contracts.
Starting a fresh cooling period has a fixed positive cost on the disk. -/
namespace KiwiLean.P5e
open Real MeasureTheory Finset
noncomputable section

def lag (N L : ℕ) (a h s : ℝ) := price N a h s - price L a h s + 1

@[simp] theorem lag_zero (N : ℕ) (a h s : ℝ) : lag N 0 a h s = price N a h s := by
  simp [lag,price,add_comm]

variable {a h s : ℝ} {N L : ℕ}

theorem price_int (ha : 0 < a) (hh : 0 < h) (M : ℕ) (x : Plane) :
    Integrable (fun y ↦ price M a h (radial (x+y))) (planar h) :=
  (integrable_const 1).add ((integrable_finsetSum _ (fun i _ ↦
    (heat_int (time_pos ha hh i) x h).const_mul (decay h^i))).const_mul h)

theorem shift_price_exact (ha : 0 < a) (hh : 0 < h) (M : ℕ) (x : Plane) :
    decay h * (∫ y, price M a h (radial (x+y)) ∂planar h) =
      price (M+1) a h (radial x) - h * heat a (radial x) + decay h - 1 := by
  have ht := time_pos ha hh
  have hi (i : ℕ) (_ : i ∈ range M) : Integrable
      (fun y ↦ decay h ^ i * heat (timeAt a h i) (radial (x+y))) (planar h) :=
    (heat_int (ht i) x h).const_mul _
  unfold price
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ hi).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_finsetSum _ hi]
  have hs (i : ℕ) : (∫ y, decay h ^ i * heat (timeAt a h i) (radial (x+y)) ∂planar h) =
      decay h ^ i * heat (timeAt a h i+h) (radial x) := by
    rw [integral_const_mul,heat_average hh (ht i)]
  simp_rw [hs]
  let f (i : ℕ) := decay h ^ i * heat (timeAt a h i) (radial x)
  have he : decay h * (∑ i ∈ range M, decay h ^ i * heat (timeAt a h i + h) (radial x)) =
      ∑ i ∈ range M, f (i+1) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have ht' : timeAt a h (i+1) = timeAt a h i+h := by simp [timeAt]; ring
    simp only [f,pow_succ',ht',mul_assoc]
  rw [mul_add,mul_one,mul_left_comm (decay h) h,he,sum_range_succ']
  simp only [f,timeAt,Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul]
  ring

namespace Mesh
variable (H : Mesh a h N)
include H

theorem lag_bounds (hl : L ≤ N) (hs : 0 ≤ s) :
    1 ≤ lag N L a h s ∧ lag N L a h s ≤ budget a := by
  let f (i : ℕ) := decay h ^ i * heat (timeAt a h i) s
  have hn (i : ℕ) : 0 ≤ f i :=
    mul_nonneg (pow_nonneg (decay_pos H.pos).le _) (heat_pos (time_pos H.radius H.pos _) _).le
  have he := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hl) (fun i _ _ ↦ hn i)) H.pos.le
  have hp := mul_nonneg H.pos.le (sum_nonneg (s := range L) (fun i _ ↦ hn i))
  have hb := price_cap H.pos H.fine H.total s hs
  unfold lag
  change 1 ≤ (1+h*∑ i ∈ range N, f i) - (1+h*∑ i ∈ range L, f i) + 1 ∧ _
  constructor
  · linarith only [he]
  · have hh : 1 ≤ price L a h s := le_add_of_nonneg_right hp
    linarith only [hh,hb]

theorem lag_step (L : ℕ) (x : Plane) :
    decay h * (∫ y, lag N L a h (radial (x+y)) ∂planar h) ≤
      lag N (L+1) a h (radial x) := by
  have hi := price_int H.radius H.pos
  have hn : 0 < N := Nat.pos_of_ne_zero (fun he ↦ by
    have hh := H.total
    simp [he] at hh)
  have hc : decay h ^ N ≤ decay h :=
    (pow_le_pow_of_le_one (decay_pos H.pos).le (decay_le H.pos) hn).trans_eq (pow_one _)
  have hl : 1 ≤ timeAt a h N := by unfold timeAt; rw [H.total]; linarith [H.radius]
  have hu := heat_upper (time_pos H.radius H.pos N) (radial_nonneg x)
  have ht := (mul_le_of_le_one_right (pow_nonneg (decay_pos H.pos).le N)
    (hu.trans (div_le_one_of_le₀ hl (time_pos H.radius H.pos N).le))).trans hc
  have he : price (N+1) a h (radial x) ≤ price N a h (radial x) + h*decay h := by
    rw [price,price,sum_range_succ]
    linarith only [mul_le_mul_of_nonneg_left ht H.pos.le]
  have hi' : Integrable (fun y ↦ price N a h (radial (x+y)) - price L a h (radial (x+y)))
      (planar h) := (hi N x).sub (hi L x)
  unfold lag
  rw [integral_add hi' (integrable_const _),
    integral_sub (hi N x) (hi L x),integral_const,probReal_univ,one_smul,
    mul_add,mul_sub,shift_price_exact H.radius H.pos,shift_price_exact H.radius H.pos]
  linarith only [he,charge H.pos]

theorem lag_start (hl : (L:ℝ)*h = a) (hs₀ : 0 ≤ s) (hs : s ≤ a) :
    lag N L a h s ≤ (1-drop/budget a) * price N a h s := by
  let f (i : ℕ) := decay h ^ i * heat (timeAt a h i) s
  have h₀ (i : ℕ) (hi : i ∈ range L) : drop ≤ a*f i := by
    have ht := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp hi).le) H.pos.le).trans_eq hl
    have hd := decay_min H.pos (ht.trans H.size)
    have ht₀ := time_pos H.radius H.pos i
    have hx : a ≤ timeAt a h i := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) H.pos.le)
    have hu : timeAt a h i ≤ 2*a := by unfold timeAt; linarith
    have hc := heat_drop H.radius hx hu
    have he := heat_mono ht₀ hs
    have hp := heat_pos ht₀ (4*a)
    have hf : (exp (-(1:ℝ)/2)-exp (-1))/2 ≤ a * heat (timeAt a h i) s := by
      linarith only [hc,mul_le_mul_of_nonneg_left he H.radius.le,mul_pos H.radius hp]
    have hq := mul_le_mul_of_nonneg_right hd
      (mul_pos H.radius (heat_pos ht₀ s)).le
    unfold f drop
    linarith only [hq,mul_le_mul_of_nonneg_left hf (exp_pos (-1)).le]
  have he := sum_le_sum h₀
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at he
  have hp : drop ≤ h*∑ i ∈ range L, f i := by
    apply le_of_mul_le_mul_left _ H.radius
    linarith only [mul_le_mul_of_nonneg_left he H.pos.le,
      congrArg (fun w : ℝ ↦ w*drop) hl]
  have hb := H.radius
  have hc : 0 < budget a := lt_of_lt_of_le (price_pos hb H.pos N 0)
    (price_cap H.pos H.fine H.total 0 le_rfl)
  have hu : price N a h s ≤ budget a := price_cap H.pos H.fine H.total s hs₀
  have hm := mul_le_mul_of_nonneg_left hu (div_nonneg drop_pos.le hc.le)
  rw [div_mul_cancel₀ _ hc.ne'] at hm
  have hz : drop ≤ price L a h s - 1 := by simpa only [price,add_sub_cancel_left] using hp
  unfold lag
  linarith only [hz,hm]

end Mesh
#print axioms Mesh.lag_step
#print axioms Mesh.lag_start
end
end KiwiLean.P5e