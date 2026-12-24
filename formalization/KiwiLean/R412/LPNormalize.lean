import KiwiLean.R412.LPVector

/-!
# R412: dyadic row normalization

At most L+1 doublings suffice when an original margin 2^(-L)
is witnessed within radius two. On infeasible inputs the same cap
is still used. No lower bound is required for the upper norm bound.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.Rescale

variable {m : ℕ}

def factor (x : Point m) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let r := factor x j
    if (r:ℚ)^2 * size x < 1 then 2*r else r

def normalized (L : ℕ) (x : Point m) := mult (factor x (L+1)) x

lemma factor_limits (x : Point m) (j : ℕ) :
    0 < factor x j ∧ factor x j ≤ 2^j ∧
    ((factor x j:ℚ)^2 * size x < 1 → factor x j = 2^j) := by
  induction j with
  | zero => simp [factor]
  | succ j ih =>
    rw [factor,pow_succ' (2:ℕ) j]
    split
    · next h =>
      rw [ih.2.2 h]
      exact ⟨by positivity,le_rfl,fun _ => rfl⟩
    · next h => exact ⟨ih.1,by omega,fun he => (h he).elim⟩

lemma factor_upper {x : Point m} (hx : size x ≤ 1) (j : ℕ) :
    (factor x j:ℚ)^2 * size x ≤ 4 := by
  induction j with
  | zero => simpa [factor] using (hx.trans (by norm_num : (1:ℚ) ≤ 4))
  | succ j ih =>
    rw [factor]
    split
    · next h => push_cast; linarith
    · exact ih

lemma normal_upper {x : Point m} (hx : size x ≤ 1) (L : ℕ) : size (normalized L x) ≤ 4 := by
  rw [normalized,size_mult]
  exact factor_upper hx _

def margin (L : ℕ) : ℚ := 1 / 2^L

lemma margin_pos (L : ℕ) : 0 < margin L := by unfold margin; positivity

lemma margin_size {x u : Point m} {L : ℕ} (hm : margin L ≤ dot x u) (hu : size u ≤ 4) :
    1 ≤ ((2:ℚ)^(L+1))^2 * size x := by
  have he : 1 ≤ dot x u * 2^L := (div_le_iff₀ (by positivity)).mp hm
  have hh := (cauchy x u).trans (mul_le_mul_of_nonneg_left hu (size_nn _))
  have hs : (1:ℚ)^2 ≤ (dot x u * 2^L)^2 := pow_le_pow_left₀ (by norm_num) he 2
  rw [mul_pow] at hs
  rw [pow_succ (2:ℚ) L]
  linarith only [hs,mul_le_mul_of_nonneg_right hh (sq_nonneg ((2:ℚ)^L))]

lemma normal_lower {x u : Point m} {L : ℕ} (hm : margin L ≤ dot x u) (hu : size u ≤ 4) :
    1 ≤ size (normalized L x) := by
  rw [normalized,size_mult]
  by_contra! h
  rw [(factor_limits x _).2.2 h,Nat.cast_pow,Nat.cast_ofNat] at h
  exact (margin_size hm hu).not_gt h

lemma normal_sign (L : ℕ) (x u : Point m) :
    0 < dot (normalized L x) u ↔ 0 < dot x u := by
  rw [normalized,dot_mult]
  exact mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (factor_limits x _).1)

#print axioms normal_lower
#print axioms normal_upper
end KiwiLean.R412.Adaptive.Rescale
