module

public import KiwiLean.P16a.RandomCount
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp

/-! Elementary binomial bounds for the mixed permutation sample. -/
@[expose] public section
namespace KiwiLean.P16a.SharpSum

variable {N t s d e k : ℕ}

lemma choose_weight (k s : ℕ) (hn : 0 < N) :
    (N.choose k:ℝ)*((s:ℝ)/N)^k ≤ (3:ℝ)^s := by
  calc
    _ ≤ ((N:ℝ)^k/k.factorial)*((s:ℝ)/N)^k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ = (s:ℝ)^k/k.factorial := by rw [div_pow]; field_simp
    _ ≤ Real.exp s := Real.pow_div_factorial_le_exp _ (by positivity) _
    _ = Real.exp 1 ^ s := by rw [← Real.exp_nat_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

lemma choose_mono_half {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N/2) :
    N.choose a ≤ N.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hb)

private lemma choose_lower (hk : 0 < k) (hkn : k ≤ N) :
    ((N:ℝ)/k)^k ≤ N.choose k := by
  have hh := Random.choose_cross hkn k
  rw [Nat.choose_self,one_mul] at hh
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast hh

/-- If both s and N-s are large compared with t, the number of choices
for the support absorbs several independent binomial costs of size t. -/
lemma choose_gap (ht : 1 ≤ t) (hn : 1024*t ≤ N) (hs : 64*t ≤ s)
    (hs' : s+64*t ≤ N) : (N.choose t:ℝ)^4 ≤ N.choose s := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  let x := (N:ℝ) / (64*t)
  have he : 16 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity)]
    linarith only [show (1024:ℝ)*t ≤ N by exact_mod_cast hn]
  have h₁ : (N.choose t:ℝ) ≤ (3*((N:ℝ)/t))^t := by
    rw [mul_pow,← inv_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact choose_weight _ _ (by omega)
  have h₂ : 3*((N:ℝ)/t) ≤ x^3 := by
    rw [show 3*((N:ℝ)/t) = 192*x by unfold x; ring]
    have hh := pow_le_pow_left₀ (by norm_num) he 2
    linarith only [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ x),he]
  have h₃ : N.choose (64*t) ≤ N.choose s := by
    by_cases h : s ≤ N/2
    · exact choose_mono_half hs h
    rw [← Nat.choose_symm (by omega : s ≤ N)]
    exact choose_mono_half (by omega) (by omega)
  calc
    _ ≤ ((x^3)^t)^4 := pow_le_pow_left₀ (by positivity)
      (h₁.trans (pow_le_pow_left₀ (by positivity) h₂ _)) _
    _ ≤ x^(64*t) := by
      rw [← pow_mul,← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ (N.choose (64*t):ℝ) := by
      simpa only [x,Nat.cast_mul,Nat.cast_ofNat] using
        choose_lower (by omega : 0 < 64*t) (by omega : 64*t ≤ N)
    _ ≤ _ := Nat.cast_le.mpr h₃

noncomputable def term (N t s d e : ℕ) : ℝ :=
  (N.choose s:ℝ)*N.choose d*t.choose e*
    (((s.choose d:ℝ)/N.choose d)*((s:ℝ)/N)^e)^4

/-- For small s the crude sampling bound leaves three powers of s/N
in addition to an exponentially decreasing factor. -/
lemma small (ht : t ≤ N) (hn : 0 < N) (hs : 16*s ≤ N)
    (hd : d+e = s+1) (hd' : d ≤ s) :
    term N t s d e ≤ 1 / (4*(N:ℝ)^2) := by
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hsn : s ≤ N := by omega
  have hb : (0:ℝ) < N.choose d := Nat.cast_pos.mpr (Nat.choose_pos (hd'.trans hsn))
  let x := (s:ℝ)/N
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1/16 := by
    unfold x
    rw [div_le_div_iff₀ hn' (by norm_num)]
    linarith only [show (16:ℝ)*s ≤ N by exact_mod_cast hs]
  have hratio : ((s.choose d:ℝ)/N.choose d)*x^e ≤ x^(s+1) := by
    rw [← hd,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (div_le_iff₀' hb).mpr (Random.choose_ratio hsn hn d)
  have hwt : (t.choose e:ℝ) * x^e ≤ 3^s :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose e ht))
      (pow_nonneg hx e)).trans (choose_weight _ _ hn)
  have hprod := mul_le_mul (mul_le_mul (choose_weight s s hn) (choose_weight d s hn)
    (by positivity) (by positivity)) hwt (by positivity) (by positivity)
  have he : (N.choose s:ℝ)*N.choose d*t.choose e*(x^(s+1))^4 =
      ((N.choose s:ℝ)*x^s * (N.choose d*x^d) * (t.choose e*x^e)) * (x^2)^s * x^3 := by
    rw [← pow_mul,show (s+1)*4 = s+d+e+2*s+3 by omega,
      pow_add,pow_add,pow_add,pow_add,pow_mul]
    ring
  unfold term
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 4)
    (by positivity)).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod
    (by positivity : 0 ≤ (x^2)^s)) (by positivity : 0 ≤ x^3)).trans ?_
  have hsq : (s:ℝ)^2 ≤ 4^s := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le) _
  have hx₃ : x^3 ≤ (1/16) * ((4:ℝ)^s / (N:ℝ)^2) := by
    rw [pow_succ',show x^2 = (s:ℝ)^2/(N:ℝ)^2 by unfold x; rw [div_pow]]
    exact mul_le_mul hx' (div_le_div_of_nonneg_right hsq (by positivity)) (by positivity)
      (by positivity)
  calc
    _ ≤ (3^s * 3^s * (3:ℝ)^s) * ((1/16:ℝ)^2)^s * (1/16 * (4^s / (N:ℝ)^2)) := by
      gcongr
    _ = (3*3*3*((1/16:ℝ)^2)*4)^s * (1/16) / (N:ℝ)^2 := by simp only [mul_pow]; ring
    _ ≤ 1 * (1/16) / (N:ℝ)^2 := by
      gcongr
      exact pow_le_one₀ (by norm_num) (by norm_num)
    _ ≤ _ := by field_simp; norm_num

end KiwiLean.P16a.SharpSum
