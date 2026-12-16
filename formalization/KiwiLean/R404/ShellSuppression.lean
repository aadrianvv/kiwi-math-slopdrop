import KiwiLean.R404.ShellFourier
import KiwiLean.R404.ShellAverages

/-! FISHER (12) and R404 (9): decay on small radius shells.
Combines the checked Fourier difference bound with a positive moment
bound on the very same lattice mass. No assumption of the desired
point-probability profile or monotonicity of its mass function is used. -/

noncomputable section

open Finset
open scoped Real

namespace KiwiLean.R404

/-- Uniform-in-volume constant for the polynomial shell envelope. -/
def shellConstant (j : ℕ) (U W S : ℝ) : ℝ :=
  max U ((2 : ℝ) ^ j * S + 2 * ((j+1 : ℕ) : ℝ) * W)

theorem suppressed_diff_of_tail {p : ℕ → ℝ} {M A D U W S : ℝ}
    (j k n : ℕ) (hn : 0 < n) (hM : 0 < M) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hW : 0 ≤ W) (hS : 0 ≤ S)
    (hk : D * ((j+2 : ℕ) : ℝ) ≤ k) (hp : ∀ l, 0 ≤ p l)
    (lower : |diff j p n| ≤ U * A / M ^ (j+1))
    (higher : ∀ l ≥ n, |diff (j+1) p l| ≤ W * A / M ^ (j+2))
    (tail : ∀ l ≥ n, ∀ L, (∑ i ∈ range L, p (l+i)) ≤ S * A * (M / (n : ℝ)) ^ k) :
    |diff j p n| ≤ shellConstant j U W S * A / M ^ (j+1) * min 1 ((M / (n : ℝ)) ^ D) := by
  let x : ℝ := M / (n : ℝ)
  let y : ℝ := x ^ D
  let C : ℝ := (2 : ℝ) ^ j * S + 2 * ((j+1 : ℕ) : ℝ) * W
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  change |diff j p n| ≤ max U C * A / M ^ (j+1) * min 1 y
  by_cases hx1 : x ≤ 1
  swap
  · have hy' : 1 ≤ y := Real.one_le_rpow (le_of_lt (lt_of_not_ge hx1)) hD
    rw [min_eq_left hy', mul_one]
    exact lower.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) (by positivity))
  rw [min_eq_right (Real.rpow_le_one hx.le hx1 hD)]
  have hk' : x ^ k ≤ y ^ (j+2) := by
    rw [← Real.rpow_natCast x, ← Real.rpow_natCast y, ← Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 hk
  have tails (l : ℕ) (hl : n ≤ l) (L : ℕ) :
      (∑ i ∈ range L, p (l+i)) ≤ S * A * y ^ (j+2) :=
    (tail l hl L).trans (mul_le_mul_of_nonneg_left hk' (by positivity))
  suffices hh : |diff j p n| ≤ C * A / M ^ (j+1) * y by
    exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) (by positivity)) hy.le)
  by_cases hMy : 1 ≤ M * y
  · let H := ⌈M*y⌉₊
    have Hpos : 0 < H := Nat.one_le_ceil_iff.mpr (mul_pos hM hy)
    have hHlo : M*y ≤ (H : ℝ) := Nat.le_ceil _
    have hHhi : (H : ℝ) ≤ 2*M*y := by
      exact (Nat.ceil_le_two_mul (by linarith : (2 : ℝ)⁻¹ ≤ M*y)).trans_eq (by ring)
    have HH : (0 : ℝ) < H := by exact_mod_cast Hpos
    have ht := finite_average_suppression Hpos j hp
      (show 0 ≤ W * A / M ^ (j+2) by positivity) tails higher
    refine ht.trans ?_
    have h1 : (2 : ℝ) ^ j * (S * A * y ^ (j+2)) / (H : ℝ) ^ (j+1) ≤
        (2 : ℝ) ^ j * S * A / M ^ (j+1) * y := by
      calc
        _ ≤ 2 ^ j * (S * A * y ^ (j+2)) / (M*y) ^ (j+1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hHlo _)
        _ = _ := by
          rw [mul_pow, pow_succ y (j+1)]
          field_simp
    have h2 : ((j+1 : ℕ) : ℝ) * (H : ℝ) * (W * A / M ^ (j+2)) ≤
        (2 * ((j+1 : ℕ) : ℝ) * W) * A / M ^ (j+1) * y := by
      calc
        _ ≤ ((j+1 : ℕ) : ℝ) * (2*M*y) * (W * A / M ^ (j+2)) := by gcongr
        _ = _ := by
          rw [pow_succ M (j + 1)]
          field_simp
    refine (add_le_add h1 h2).trans_eq ?_
    unfold C
    ring
  have hMy' : M*y ≤ 1 := le_of_lt (lt_of_not_ge hMy)
  have hyM : y ≤ 1/M := (le_div_iff₀ hM).mpr (by rwa [mul_comm])
  have hyP : y ^ (j+1) ≤ 1 / M ^ (j+1) := by
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ hy.le hyM (j+1)
  have pbd (l : ℕ) (hl : n ≤ l) : |p l| ≤ S * A * y ^ (j+2) := by
    rw [abs_of_nonneg (hp l)]
    simpa using tails l hl 1
  have hs := stepDiff_le_of_bound 1 j pbd n le_rfl
  rw [stepDiff_one] at hs
  calc
    _ ≤ 2 ^ j * (S * A * y ^ (j+2)) := hs
    _ = (2 ^ j * S * A * y ^ (j+1)) * y := by rw [pow_succ y (j+1)]; ring
    _ ≤ (2 ^ j * S * A * (1 / M ^ (j+1))) * y := by gcongr
    _ = (2 ^ j * S) * A / M ^ (j+1) * y := by ring
    _ ≤ _ := by
      have hC : (2 : ℝ) ^ j * S ≤ C := le_add_of_nonneg_right (by positivity)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hA) (by positivity)) hy.le

/-- The order-k positive moment bound, the input coming from truncation
inside the finite-radius shell (VOLUME (2) and its near-critical extension).
This is not a high-frequency, local-probability or likelihood assumption. -/
def ShellMoment (p : ℕ → ℝ) (A M S : ℝ) (k : ℕ) : Prop :=
  Summable (fun l : ℕ => (l : ℝ) ^ k * p l) ∧
  (∑' l : ℕ, (l : ℝ) ^ k * p l) ≤ S * A * M ^ k

theorem finite_tail_of_moment {p : ℕ → ℝ} {A M S : ℝ} {k n : ℕ}
    (hp : ∀ l, 0 ≤ p l) (hn : 0 < n) (mom : ShellMoment p A M S k) :
    ∀ l ≥ n, ∀ L, (∑ i ∈ range L, p (l+i)) ≤ S * A * (M / (n : ℝ)) ^ k := by
  intro l hl L
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hn' _)).mpr
  calc
    _ = ∑ i ∈ range L, p (l+i) * (n : ℝ) ^ k := by rw [sum_mul]
    _ ≤ ∑ i ∈ range L, ((l+i : ℕ) : ℝ) ^ k * p (l+i) := by
      apply sum_le_sum
      intro i hi
      have hnli : (n : ℝ) ≤ ((l+i : ℕ) : ℝ) := by exact_mod_cast (show n ≤ l+i by omega)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn'.le hnli k) (hp _)).trans_eq (mul_comm _ _)
    _ = ∑ i ∈ Ico l (l+L), (i : ℝ) ^ k * p i := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ ≤ ∑' i : ℕ, (i : ℝ) ^ k * p i := mom.1.sum_le_tsum _ (fun i _ => mul_nonneg (by positivity) (hp i))
    _ ≤ _ := mom.2

/-- R404 PROOF (9), in the natural two factors r^{-a} and M^{-(j+1)}.
The exponential hypothesis is exactly on the characteristic function of
p and the moment hypothesis is on p itself. -/
theorem shell_eq9_of_fourier_moment {p : ℕ → ℝ} {r a c d E S D : ℝ}
    (j k n : ℕ) (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hn : 0 < n)
    (hE : 0 ≤ E) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hk : D * ((j+2 : ℕ) : ℝ) ≤ k)
    (hp : ∀ l, 0 ≤ p l) (hpsum : Summable p)
    (env : ShellFourierEnvelope p (E * r ^ (-a)) c r d)
    (mom : ShellMoment p (r ^ (-a)) (r ^ d) S k) :
    |diff j p n| ≤ shellConstant j (fourierConstant d c j * E)
      (fourierConstant d c (j+1) * E) S * r ^ (-a) / (r ^ d) ^ (j+1) *
        min 1 ((r ^ d / (n : ℝ)) ^ D) := by
  have hpabs : Summable (fun l => |p l|) := by simpa only [abs_of_nonneg (hp _)] using hpsum
  have hM : 0 < r ^ d := by positivity
  have hA : 0 ≤ r ^ (-a) := by positivity
  have W : 0 ≤ fourierConstant d c (j+1) * E :=
    mul_nonneg (fourierConstant_pos hd hc _).le hE
  refine suppressed_diff_of_tail j k n hn hM hA hD W hS hk hp ?_ ?_ (finite_tail_of_moment hp hn mom)
  · simpa only [mul_assoc] using diff_le_of_shellFourier hpabs (mul_nonneg hE hA) hc hr hd env j n
  · intro l hl
    simpa only [mul_assoc] using diff_le_of_shellFourier hpabs (mul_nonneg hE hA) hc hr hd env (j+1) l

/-- Same exponent arrangement as the dyadic accumulation lemma. -/
theorem shell_eq9 {p : ℕ → ℝ} {r a c d E S D : ℝ}
    (j k n : ℕ) (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hn : 0 < n)
    (hE : 0 ≤ E) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hk : D * ((j+2 : ℕ) : ℝ) ≤ k)
    (hp : ∀ l, 0 ≤ p l) (hpsum : Summable p)
    (env : ShellFourierEnvelope p (E * r ^ (-a)) c r d)
    (mom : ShellMoment p (r ^ (-a)) (r ^ d) S k) :
    |diff j p n| ≤ shellConstant j (fourierConstant d c j * E)
      (fourierConstant d c (j+1) * E) S * r ^ (-(a + d * (1 + j))) *
        min 1 ((r ^ d / (n : ℝ)) ^ D) := by
  have h := shell_eq9_of_fourier_moment j k n hr hc hd hn hE hS hD hk hp hpsum env mom
  rw [mul_div_assoc, ← Real.rpow_natCast (r ^ d), ← Real.rpow_mul hr.le,
    ← Real.rpow_sub hr] at h
  have he : -a - d * ((j+1 : ℕ) : ℝ) = -(a + d * (1 + j)) := by
    push_cast
    ring
  simpa only [he] using h

#print axioms finite_tail_of_moment
#print axioms shell_eq9

end KiwiLean.R404
