import KiwiLean.R199.LogDivisor

/-!
# R199: uniform short-scale continuity of sign averages

If the reciprocal mass of the negative primes up to X is bounded by
C then |A(X)-A(Y)| log X ≤ exp(4C) (68+4 log(X/Y)) for 1 ≤ Y ≤ X.
The proof uses the signed divisor kernel and elementary logarithmic
weights. In particular it does not invoke a mean-value theorem for
multiplicative functions.
-/

namespace KiwiLean.R199.Sign

open Finset Real
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

variable (h : Sign)

def profile (X : ℝ) := ∑ d ∈ segment ⌊X⌋₊, h.kernel d / (d:ℝ)
def full (X : ℝ) := ∑ d ∈ segment ⌊X⌋₊, h.major d
def cost (X : ℝ) := ∑ d ∈ segment ⌊X⌋₊, h.major d / (d:ℝ)

theorem cost_nonneg (X : ℝ) : 0 ≤ h.cost X :=
  sum_nonneg fun d _ => div_nonneg (h.major_nonneg d) (by positivity)

theorem cost_le {X : ℝ} {C : ℝ} (hc : mass (h.negPrimes ⌊X⌋₊) ≤ C) :
    h.cost X ≤ exp (4*C) :=
  (h.major_mass ⌊X⌋₊).trans (exp_le_exp.mpr (by linarith))

theorem cost_mono {Y X : ℝ} (hy : Y ≤ X) : h.cost Y ≤ h.cost X :=
  sum_le_sum_of_subset_of_nonneg (show segment ⌊Y⌋₊ ⊆ segment ⌊X⌋₊ from
    Icc_subset_Icc_right (Nat.floor_mono hy)) fun d _ _ =>
      div_nonneg (h.major_nonneg d) (by positivity)

/-- Pointwise floor error, with the true unweighted kernel mass. -/
theorem avg_profile_diff {X : ℝ} (hx : 0 < X) :
    |h.avg X - h.profile X| ≤ h.full X / X := by
  rw [avg_kernel,profile,← sum_sub_distrib,full,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
  have he : h.kernel d * ((⌊X/d⌋₊:ℝ)/X) - h.kernel d / d =
      h.kernel d * ((⌊X/d⌋₊:ℝ) - X/d) / X := by field_simp
  rw [he,abs_div,abs_of_pos hx,abs_mul,abs_kernel]
  apply div_le_div_of_nonneg_right _ hx.le
  apply mul_le_of_le_one_right (h.major_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith [Nat.floor_le (div_pos hx dp).le,Nat.lt_floor_add_one (X/d)]

private theorem log_err {X : ℝ} (xp : 0 < X) {d : ℕ} (hd : d ∈ segment ⌊X⌋₊) :
    h.major d * log X ≤ h.major d * log d + X * (h.major d / d) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
  have l := log_le_sub_one_of_pos (div_pos xp dp)
  rw [log_div xp.ne' dp.ne'] at l
  have le := mul_le_mul_of_nonneg_left (show log X - log d ≤ X/d by linarith) (h.major_nonneg d)
  rw [mul_sub,← mul_div_assoc,mul_comm (h.major d) X,mul_div_assoc] at le
  linarith

theorem full_cost {X : ℝ} (xp : 0 < X) : h.full X * log X ≤ 15 * X * h.cost X := by
  have hg := sum_le_sum (fun _ hd => h.log_err xp hd)
  rw [← sum_mul,sum_add_distrib,← mul_sum] at hg
  have hs := h.major_log_sum (X := X) (fun _ => 1) (by simp)
  simp only [mul_one] at hs
  have hb : ∑ d ∈ segment ⌊X⌋₊, h.major d * log d ≤ 14*X*h.cost X := by
    refine hs.trans ?_
    rw [cost,mul_sum]
    apply sum_le_sum
    intro d _
    convert mul_le_mul_of_nonneg_left (psi_bound (show 0 ≤ X/d by positivity))
      (show 0 ≤ 2*h.major d by have := h.major_nonneg d; positivity) using 1
    ring
  unfold cost full at *
  linarith

theorem avg_profile_log {X : ℝ} (hx : 1 ≤ X) :
    |h.avg X - h.profile X| * log X ≤ 15 * h.cost X := by
  have xp := zero_lt_one.trans_le hx
  apply (mul_le_mul_of_nonneg_right (h.avg_profile_diff xp) (log_nonneg hx)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ xp]
  linarith [h.full_cost xp]

private def strip (Y : ℝ) (n : ℕ) := if Y < (n:ℝ) then (n:ℝ)⁻¹ else 0

private theorem strip_cost {Y X : ℝ} (yp : 0 < Y) (hle : Y ≤ X)
    {d : ℕ} (hd : d ∈ segment ⌊X⌋₊) :
    2*h.major d * (∑ m ∈ segment ⌊X/d⌋₊, Λ m * strip Y (d*m)) ≤
      2 * (log (X/Y)+11) * (h.major d / d) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from lo)
  have xp := yp.trans_le hle
  have ox := (one_le_div dp).mpr ((Nat.cast_le.mpr hi).trans (Nat.floor_le xp.le))
  have hs := mangoldtMass_strip (div_pos yp dp) (div_le_div_of_nonneg_right hle dp.le) ox
  rw [div_div_div_cancel_right₀ dp.ne'] at hs
  have he (m : ℕ) : Λ m * strip Y (d*m) =
      (if Y/d < (m:ℝ) then Λ m / (m:ℝ) else 0) / d := by
    simp only [strip,Nat.cast_mul,div_lt_iff₀ dp,mul_comm (m:ℝ)]
    split
    · rw [mul_inv]
      ring
    · simp
  simp_rw [he]
  rw [← sum_div]
  have e := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs dp.le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.major_nonneg d))
  exact e.trans_eq (by ring)

theorem profile_log {Y X : ℝ} (hy : 1 ≤ Y) (hle : Y ≤ X) :
    |h.profile X - h.profile Y| * log X ≤ (22+3*log (X/Y))*h.cost X := by
  have yp := zero_lt_one.trans_le hy
  have xp := yp.trans_le hle
  have pos := log_nonneg (hy.trans hle)
  have hsub : segment ⌊Y⌋₊ ⊆ segment ⌊X⌋₊ := Icc_subset_Icc_right (Nat.floor_mono hle)
  have ht := h.major_log_sum (X := X) (strip Y) (by intro n; unfold strip; split <;> positivity)
  have hsum := ht.trans (sum_le_sum fun _ hd => h.strip_cost yp hle hd)
  rw [← mul_sum] at hsum
  rw [profile,profile,← sum_sdiff_eq_sub hsub]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) pos).trans
  rw [sum_mul]
  let S := segment ⌊X⌋₊ \ segment ⌊Y⌋₊
  have bound (d : ℕ) (hd : d ∈ S) :
      |h.kernel d / (d:ℝ)| * log X ≤ h.major d * log d * strip Y d + log (X/Y) * (h.major d / d) := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hd
    have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp h₁).1)
    have hlt : Y < d := (Nat.floor_lt yp.le).mp (lt_of_not_ge
      (fun hh => h₂ (mem_Icc.mpr ⟨(mem_Icc.mp h₁).1,hh⟩)))
    have hlog : log X - log d ≤ log (X/Y) := by
      rw [log_div xp.ne' yp.ne']
      linarith [log_le_log yp hlt.le]
    rw [abs_div,abs_of_pos dp,abs_kernel,strip,ite_eq_left hlt]
    have he := mul_le_mul_of_nonneg_left hlog (div_nonneg (h.major_nonneg d) dp.le)
    rw [show h.major d * log d * (d:ℝ)⁻¹ = h.major d / d * log d by ring]
    linarith
  apply le_trans (sum_le_sum bound)
  rw [sum_add_distrib,← mul_sum]
  have sub : S ⊆ segment ⌊X⌋₊ := sdiff_subset
  have nc : ∑ d ∈ S, h.major d / d ≤ h.cost X :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => div_nonneg (h.major_nonneg _) (by positivity)
  have ng : ∑ d ∈ S, h.major d * log d * strip Y d ≤ 2 * (log (X/Y)+11)*h.cost X := by
    apply le_trans _ hsum
    refine sum_le_sum_of_subset_of_nonneg sub ?_
    intro d hd _
    have hl := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast (mem_Icc.mp hd).1)
    have hm := h.major_nonneg d
    unfold strip
    split <;> positivity
  linarith [mul_le_mul_of_nonneg_left nc (log_nonneg ((one_le_div yp).mpr hle))]

theorem avg_continuity {Y X : ℝ} (hy : 1 ≤ Y) (hle : Y ≤ X)
    {C : ℝ} (hc : mass (h.negPrimes ⌊X⌋₊) ≤ C) :
    |h.avg X - h.avg Y| * log X ≤ exp (4*C)*(68+4*log (X/Y)) := by
  have yp := zero_lt_one.trans_le hy
  have xp := yp.trans_le hle
  have lx := log_nonneg (hy.trans hle)
  have lr := log_nonneg ((one_le_div yp).mpr hle)
  have hc' := h.cost_le hc
  by_cases hx : log X ≤ 2*log Y
  · have h₁ := h.avg_profile_log (hy.trans hle)
    have h₂ := h.profile_log hy hle
    have h₃ := h.avg_profile_log hy
    have ct := h.cost_mono hle
    have step := mul_le_mul_of_nonneg_left hx (abs_nonneg (h.avg Y - h.profile Y))
    have ab : |h.avg X - h.avg Y| ≤ |h.avg X - h.profile X| +
        |h.profile X - h.profile Y| + |h.avg Y - h.profile Y| := by
      linarith [abs_sub_le (h.avg X) (h.profile X) (h.profile Y),
        abs_sub_le (h.avg X) (h.profile Y) (h.avg Y),abs_sub_comm (h.avg Y) (h.profile Y)]
    linarith [mul_le_mul_of_nonneg_right ab lx,exp_pos (4*C),
      mul_le_mul_of_nonneg_right hc' lr,mul_nonneg (exp_pos (4*C)).le lr]
  · have le : |h.avg X - h.avg Y| ≤ 2 := by
      linarith [abs_sub (h.avg X) (h.avg Y),h.avg_abs_le_one xp,h.avg_abs_le_one yp]
    have ce : 0 ≤ C := (mass_nonneg _).trans hc
    have h1 := Real.one_le_exp (show 0 ≤ 4*C by positivity)
    have ht : log X ≤ 2*log (X/Y) := by rw [Real.log_div xp.ne' yp.ne']; linarith
    have bound := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 68+4*log (X/Y) by positivity)
    linarith [mul_le_mul_of_nonneg_right le lx]
    
end
end KiwiLean.R199.Sign
