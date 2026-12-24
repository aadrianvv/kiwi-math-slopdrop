import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! K1613 equation (4): signed lattice derivatives on a one-sided
mass window. A secant of length H estimates a first difference without
assuming positivity of the marked Fourier coefficients. -/
noncomputable section
namespace KiwiLean.R404.Shape

def fd (u : ℕ → ℝ) (n : ℕ) := u (n+1)-u n

theorem fd_drift {u : ℕ → ℝ} {D : ℝ} (_hD : 0≤D) {n : ℕ}
    (second : ∀ j ≥ n, |fd u (j+1)-fd u j|≤D) (i : ℕ) :
    |fd u (n+i)-fd u n|≤(i:ℝ)*D := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_succ, Nat.cast_succ]
    have hd := second (n+i) (Nat.le_add_right n i)
    calc
      _ = |(fd u (n+i+1)-fd u (n+i))+(fd u (n+i)-fd u n)| := by congr 1; ring
      _ ≤ |fd u (n+i+1)-fd u (n+i)|+|fd u (n+i)-fd u n| := abs_add_le ..
      _ ≤ _ := by linarith

theorem secant_remainder {u : ℕ → ℝ} {D : ℝ} (hD : 0≤D) {n : ℕ}
    (second : ∀ j ≥ n, |fd u (j+1)-fd u j|≤D) (H : ℕ) :
    |u (n+H)-u n-(H:ℝ)*fd u n| ≤ (H:ℝ)^2*D := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.add_succ, Nat.cast_succ]
    calc
      _ = |(u (n+H)-u n-(H:ℝ)*fd u n)+(fd u (n+H)-fd u n)| := by
        unfold fd; congr 1; ring
      _ ≤ |u (n+H)-u n-(H:ℝ)*fd u n|+|fd u (n+H)-fd u n| := abs_add_le ..
      _ ≤ (H:ℝ)^2*D+(H:ℝ)*D := add_le_add ih (fd_drift hD second H)
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg H : (0:ℝ)≤H) hD]

theorem signed_secant {u : ℕ → ℝ} {A D : ℝ} (hD : 0≤D) {n H : ℕ}
    (hH : 0<H) (value : ∀ j ≥ n, |u j|≤A)
    (second : ∀ j ≥ n, |fd u (j+1)-fd u j|≤D) :
    |fd u n| ≤ 2*A/(H:ℝ)+(H:ℝ)*D := by
  have Hp : (0:ℝ)<H := by exact_mod_cast hH
  have hs := secant_remainder hD second H
  have hv := abs_sub (u (n+H)) (u n)
  have hau := value (n+H) (Nat.le_add_right n H)
  have han := value n le_rfl
  have HE : (H:ℝ)*fd u n = (u (n+H)-u n)-(u (n+H)-u n-(H:ℝ)*fd u n) := by ring
  have hab : (H:ℝ)*|fd u n| ≤ 2*A+(H:ℝ)^2*D := by
    calc
      _ = |(H:ℝ)*fd u n| := by rw [abs_mul, abs_of_pos Hp]
      _ = |(u (n+H)-u n)-(u (n+H)-u n-(H:ℝ)*fd u n)| := congrArg abs HE
      _ ≤ |u (n+H)-u n|+|u (n+H)-u n-(H:ℝ)*fd u n| := abs_sub ..
      _ ≤ _ := by linarith
  have hh : |fd u n| ≤ (2*A+(H:ℝ)^2*D)/(H:ℝ) :=
    (le_div_iff₀ Hp).mpr (by simpa only [mul_comm |fd u n|] using hab)
  calc
    _ ≤ _ := hh
    _ = _ := by field_simp [Hp.ne']

/-- Square-root interpolation at every point of the half-line, with
no sign, monotonicity or smoothness assumption. -/
theorem signed_first_difference {u : ℕ → ℝ} {A D : ℝ} (hA : 0<A) (hD : 0<D) {n : ℕ}
    (value : ∀ j ≥ n, |u j|≤A)
    (second : ∀ j ≥ n, |fd u (j+1)-fd u j|≤D) :
    |fd u n| ≤ 4*Real.sqrt (A*D) := by
  let s := Real.sqrt (A/D)
  have sp : 0<s := Real.sqrt_pos.2 (div_pos hA hD)
  have ss : s^2*D=A := by
    dsimp [s]
    rw [Real.sq_sqrt (div_nonneg hA.le hD.le),div_mul_cancel₀ _ hD.ne']
  have root : s*D=Real.sqrt (A*D) := by
    have H : A*D=(s*D)^2 := by rw [←ss]; ring
    rw [H,Real.sqrt_sq (mul_nonneg sp.le hD.le)]
  rw [←root]
  by_cases hs : 1≤s
  · let H := ⌈s⌉₊
    have hHs : s≤(H:ℝ) := Nat.le_ceil s
    have Hp : (0:ℝ)<H := sp.trans_le hHs
    have hH : 0<H := by exact_mod_cast Hp
    have hHi : (H:ℝ)<s+1 := Nat.ceil_lt_add_one sp.le
    have hHD : (H:ℝ)*D≤2*s*D := by nlinarith [mul_le_mul_of_nonneg_right (show (H:ℝ)≤2*s by linarith) hD.le]
    have frac : 2*A/(H:ℝ)≤2*s*D := by
      apply (div_le_iff₀ Hp).mpr
      have Hm := mul_le_mul_of_nonneg_right hHs (mul_nonneg sp.le hD.le)
      nlinarith
    have E := signed_secant hD.le hH value second
    linarith
  · have hd : |fd u n|≤2*A := by
      have H := abs_sub (u (n+1)) (u n)
      have hn := value n le_rfl
      have hnext := value (n+1) (Nat.le_succ n)
      unfold fd; linarith
    have sm : s^2≤s := by nlinarith [mul_nonneg sp.le (show 0≤1-s by linarith)]
    have m := mul_le_mul_of_nonneg_right sm hD.le
    linarith [mul_nonneg sp.le hD.le]

#print axioms signed_secant
#print axioms signed_first_difference
end KiwiLean.R404.Shape
end
