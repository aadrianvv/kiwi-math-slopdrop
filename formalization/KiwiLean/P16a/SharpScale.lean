module

public import KiwiLean.P16a.SupportUpper
public import KiwiLean.P16a.PrimesGrowth

/-! Scale comparisons and the rounding error in the sharp small-excess construction. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real Asymptotics
open scoped Nat.Prime

private lemma prime_count_small (n : ℕ) : π n ≤ n := by
  have hs : Nat.primesLE n ⊆ Icc 1 n := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,Nat.le_of_mem_primesLE hp⟩
  simpa only [Nat.primesLE_card_eq_primeCounting,Nat.card_Icc,Nat.add_sub_cancel]
    using card_le_card hs

private lemma pool_scale :
    ∀ᶠ n : ℕ in atTop,
      let W := ⌊(n:ℝ)^((1:ℝ)/3)⌋₊
      let N := π W / 8
      (n:ℝ)^((1:ℝ)/3) ≤ 64 * N * log n := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := eventually_mul_rpow_le_primeCounting (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (1:ℝ)/4 < 1/3) (by norm_num : (0:ℝ) < 8)
  filter_upwards [ht.eventually_ge_atTop 8,hs,eventually_gt_atTop 1] with n hx hp hn W N
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_pos hn'
  change 8 ≤ (n:ℝ)^((1:ℝ)/3) at hx
  have hw : (8:ℝ) ≤ π W := by
    exact le_trans (by linarith only [one_le_rpow hn'.le (by norm_num : (0:ℝ) ≤ 1/4)]) hp
  have hw' : 8 ≤ π W := by exact_mod_cast hw
  have hN : (π W:ℝ) ≤ 16 * N := by
    exact_mod_cast (show π W ≤ 16 * N by unfold N; omega)
  have he := primeCounting_mul_log_lower hx
  rw [log_rpow (zero_lt_one.trans hn')] at he
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  change (n:ℝ)^((1:ℝ)/3) * (log 2 / 4) ≤ (π W:ℝ) * (1/3 * log n) at he
  linarith only [he,mul_le_mul_of_nonneg_right hN hl.le,
    mul_le_mul_of_nonneg_left hlog (rpow_nonneg (Nat.cast_nonneg n) ((1:ℝ)/3)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hl.le]

private lemma excess_scale {A : ℕ} {t : ℕ → ℕ}
    (ho : (fun n => (t n:ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)/(log n)^(A+1))) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let W := ⌊(n:ℝ)^((1:ℝ)/3)⌋₊
      let N := π W / 8
      (t n:ℝ) * (log n)^A ≤ δ * N := by
  filter_upwards [pool_scale,ho.bound (by positivity : 0 < δ/64),eventually_gt_atTop 1]
    with n hs ht hn W N
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_pos hn'
  change (n:ℝ)^((1:ℝ)/3) ≤ 64 * N * log n at hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity),pow_succ] at ht
  apply le_of_mul_le_mul_right _ hl
  linarith only [ht,mul_le_mul_of_nonneg_left hs hd.le]

private lemma endpoint_scale (A : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (π ⌊(n:ℝ)^((1:ℝ)/3)⌋₊:ℝ) * (log n)^A ≤ δ * π n.sqrt := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ) < 1/12)).bound hd
  have hs := eventually_mul_rpow_le_primeCounting_sqrt (by norm_num : (0:ℝ) < 5/12)
    (by norm_num) zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,hs,eventually_gt_atTop 1]
    with n hl hp hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl' := log_pos hn'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,rpow_natCast,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hl
  rw [one_mul] at hp
  have hw := (Nat.cast_le (α := ℝ) |>.mpr
    (prime_count_small ⌊(n:ℝ)^((1:ℝ)/3)⌋₊)).trans (Nat.floor_le (by positivity))
  refine (mul_le_mul hw hl (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm,← rpow_add (zero_lt_one.trans hn'), show (1:ℝ)/3+1/12 = 5/12 by norm_num]
  exact mul_le_mul_of_nonneg_left hp hd.le

/-- Eventual size and prime-count constraints for the pool and private endpoints. -/
theorem sharp_parameters {A : ℕ} {t : ℕ → ℕ} (_ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (ho : (fun n => (t n:ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)/(log n)^(A+1))) :
    ∀ᶠ n : ℕ in atTop,
      let W := ⌊(n:ℝ)^((1:ℝ)/3)⌋₊
      let N := π W / 8
      W^3 ≤ n ∧ W*100 ≤ n.sqrt ∧ 1024*t n ≤ N ∧ N+2*(N+t n) ≤ π W := by
  have hs := eventually_mul_rpow_le_primeCounting_sqrt (by norm_num : (0:ℝ) < 1/3)
    (by norm_num) (by norm_num : (0:ℝ) < 100)
  filter_upwards [excess_scale ho (by norm_num : (0:ℝ) < 1/1024),hs,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with n ht hp hl W N
  have hw : (W:ℝ) ≤ (n:ℝ)^((1:ℝ)/3) := Nat.floor_le (by positivity)
  have hc : W^3 ≤ n := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hw 3
    rw [← rpow_mul_natCast (Nat.cast_nonneg n),
      show 1/3 * (↑(3:ℕ):ℝ) = 1 by norm_num,rpow_one] at hh
    exact_mod_cast hh
  have hn : W*100 ≤ n.sqrt := by
    have hh := (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 100)).trans hp
    rw [mul_comm] at hh
    exact (show W*100 ≤ π n.sqrt by exact_mod_cast hh).trans (prime_count_small _)
  have hN : 1024*t n ≤ N := by
    change (t n:ℝ)*(log n)^A ≤ 1/1024 * N at ht
    have h₁ := mul_le_mul_of_nonneg_left (one_le_pow₀ (show 1 ≤ log n from hl) (n := A))
      (Nat.cast_nonneg (α := ℝ) (t n))
    exact_mod_cast (show 1024*(t n:ℝ) ≤ N by linarith only [ht,h₁])
  exact ⟨hc,hn,hN,by unfold N at *; omega⟩

private lemma sharp_numeric {P N S t F : ℕ} {L Q δ : ℝ} (ht : 1 ≤ t)
    (hN : 1024*t ≤ N) (hp : N+2*(N+t) ≤ P) (hL : 1 ≤ L) (hQ : 1 ≤ Q)
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (hdL : 1 ≤ δ*L)
    (hP : (P:ℝ)*Q ≤ δ*S) (hT : (t:ℝ)*Q ≤ δ*N)
    (h : ∀ l : ℕ, (((N+t)*l:ℕ):ℝ) + 2*(P:ℝ) + 4 + (S:ℝ)/(Q*L) ≤ 2*(S:ℝ) →
      (N-64*t)*(l+2)+1 ≤ F) (hu : F ≤ 2*S+1) :
    |(F:ℝ) - 2*S| ≤ 200 * δ * ((S:ℝ)/Q) := by
  have hL₀ : 0 < L := by linarith
  have hQ₀ : 0 < Q := by linarith
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm : 0 < (N:ℝ) + t := by positivity
  let R := (S:ℝ)/Q
  have hR : R ≤ S := div_le_self (Nat.cast_nonneg _) hQ
  have hP' : (P:ℝ) ≤ δ*R := by
    unfold R
    rw [← mul_div_assoc,le_div_iff₀ hQ₀]
    exact hP
  have htail : (S:ℝ)/(Q*L) ≤ δ*R := by
    rw [div_mul_eq_div_div,div_le_iff₀ hL₀,mul_right_comm]
    exact le_mul_of_one_le_left (by positivity) hdL
  have hδS : δ*R ≤ (S:ℝ)/16 := by
    linarith only [mul_le_mul_of_nonneg_left hR hd.le,
      mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) S)]
  have hp₄ : (4:ℝ) ≤ P := by exact_mod_cast (by omega : 4 ≤ P)
  have hmp : (N:ℝ) + t ≤ P := by exact_mod_cast (by omega : N + t ≤ P)
  let Y := 2*(S:ℝ) - 2*P - 4 - S/(Q*L)
  have hy : 0 ≤ Y := by unfold Y; linarith only [hδS,hP',htail,hp₄]
  let l := ⌊Y / ((N:ℝ)+t)⌋₊
  have hlo : (l:ℝ)*(N+t) ≤ Y := (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg hy hm.le))
  have hhi : Y < ((l:ℝ)+1)*(N+t) := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one _)
  have hf := h l (by push_cast; unfold Y at hlo; linarith only [hlo])
  have hf' : ((N:ℝ)-64*t)*(l+2)+1 ≤ F := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr hf
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)] at hh
    push_cast at hh
    exact hh
  have hnl : (N:ℝ)*l ≤ 2*S := by
    unfold Y at hlo
    linarith only [hlo,hp₄,show (0:ℝ) ≤ S/(Q*L) by positivity,
      show (0:ℝ) ≤ (t:ℝ)*l by positivity]
  have htl : (t:ℝ)*l ≤ 2*δ*R := by
    unfold R
    rw [← mul_div_assoc,le_div_iff₀ hQ₀]
    apply le_of_mul_le_mul_right _ hN₀
    linarith only [mul_le_mul_of_nonneg_right hT (show 0 ≤ (l:ℝ)*N by positivity),
      mul_le_mul_of_nonneg_right hnl (show 0 ≤ δ*(N:ℝ) by positivity)]
  have hNt : (64:ℝ)*t ≤ N := by exact_mod_cast (by omega : 64*t ≤ N)
  have hu' : (F:ℝ) ≤ 2*S + 1 := by exact_mod_cast hu
  change _ ≤ 200*δ*R
  unfold Y at hhi
  rw [abs_le]
  constructor <;> linarith only [hP',hp₄,hmp,htail,hhi,hf',htl,hNt,hu']

/-- Choosing the largest affordable integer path length loses at most
one row's worth of primes. The pool scale and the extra rows are both
negligible at the prescribed inverse logarithmic precision. -/
theorem sharp_error_of {A : ℕ} {t : ℕ → ℕ} (ht : ∀ᶠ n in atTop, 1 ≤ t n)
    (ho : (fun n => (t n:ℝ)) =o[atTop]
      (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)/(log n)^(A+1)))
    (h : ∀ᶠ n : ℕ in atTop,
      let W := ⌊(n:ℝ)^((1:ℝ)/3)⌋₊
      let N := π W / 8
      let S := π n.sqrt
      ∀ l : ℕ, (((N+t n)*l:ℕ):ℝ) + 2*(π W:ℝ) + 4 + (S:ℝ)/(log n)^(A+1) ≤ 2*(S:ℝ) →
        (N-64*t n)*(l+2)+1 ≤ f (π n+t n) n) :
    (fun n => (f (π n+t n) n:ℝ) - 2*π n.sqrt) =o[atTop]
      (fun n : ℕ => (π n.sqrt:ℝ)/(log n)^A) := by
  refine isLittleO_iff.mpr fun ε he => ?_
  let δ := min (ε/200) (1/16)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/16 := min_le_right _ _
  have he' : 200 * δ ≤ ε := by linarith only [show δ ≤ ε/200 from min_le_left _ _]
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht,sharp_parameters ht ho,h,endpoint_scale A hd,excess_scale ho hd,
    hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (1/δ)] with n ht' hp hh hP hT hL hL'
  change 1 ≤ log n at hL
  have hdL : 1 ≤ δ * log n := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp hL'
  have hu := f_le_classical (by omega : π n < π n+t n)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg
    (by positivity : 0 ≤ (π n.sqrt:ℝ)/(log n)^A)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity))
  apply sharp_numeric ht' hp.2.2.1 hp.2.2.2 hL (one_le_pow₀ hL) hd hd' hdL hP hT _ hu
  intro l
  simpa only [pow_succ] using hh l

end KiwiLean.P16a
