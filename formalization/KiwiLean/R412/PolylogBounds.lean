import KiwiLean.R412.ForestGrid

/-!
# Polylogarithmic bounds for the fixed-host clock and joint grid

The degree is tracked against the very same integer ceiling logarithm
used by the random grid. In particular a polynomial number of tests costs
one logarithm in the tuple length, not a factor equal to the test count.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Polylog
open Perturbation

structure Bound (n : ℕ) (x C : ℝ) (k : ℕ) : Prop where
  nn : 0 ≤ x
  le : x ≤ C * (levels n:ℝ)^k

variable {n : ℕ} {x y C B : ℝ} {k j : ℕ}

lemma level_one (hn : 2 ≤ n) : 1 ≤ levels n :=
  Nat.clog_pos (by decide) (by omega)

lemma Bound.fixed (n : ℕ) (hx : 0 ≤ x) : Bound n x x 0 :=
  ⟨hx,by simp⟩

lemma Bound.nat (n : ℕ) {x h : ℕ} (hx : x ≤ h) :
    Bound n (x:ℝ) (h:ℝ) 0 :=
  ⟨by positivity,by simpa using (Nat.cast_le.mpr hx : (x:ℝ) ≤ h)⟩

lemma Bound.level (n : ℕ) : Bound n (levels n:ℝ) 1 1 :=
  ⟨by positivity,by simp⟩

lemma Bound.change (a : Bound n x C k) (h : x = y) : Bound n y C k := h ▸ a

lemma Bound.mono (a : Bound n x C k) (hy : 0 ≤ y) (h : y ≤ x) :
    Bound n y C k := ⟨hy,h.trans a.le⟩

lemma Bound.raise (a : Bound n x C k) (hn : 2 ≤ n) (h : k ≤ j) :
    Bound n x C j := by
  have he : 1 ≤ (levels n:ℝ) := by exact_mod_cast level_one hn
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left (a.nn.trans a.le)
    (pow_pos (zero_lt_one.trans_le he) _)
  exact ⟨a.nn,a.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he h) hc)⟩

lemma Bound.add (a : Bound n x C k) (b : Bound n y B k) : Bound n (x+y) (C+B) k :=
  ⟨add_nonneg a.nn b.nn, by rw [add_mul]; exact add_le_add a.le b.le⟩

lemma Bound.sup (a : Bound n x C k) (b : Bound n y B k) : Bound n (max x y) (max C B) k := by
  refine ⟨a.nn.trans (le_max_left _ _),max_le ?_ ?_⟩
  · exact a.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact b.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

lemma Bound.mul (a : Bound n x C k) (b : Bound n y B j) : Bound n (x*y) (C*B) (k+j) := by
  refine ⟨mul_nonneg a.nn b.nn,(mul_le_mul a.le b.le b.nn (a.nn.trans a.le)).trans_eq ?_⟩
  rw [pow_add,mul_mul_mul_comm]

lemma Bound.div (a : Bound n x C k) (b : Bound n y⁻¹ B j) : Bound n (x/y) (C*B) (k+j) := by
  rw [div_eq_mul_inv]
  exact a.mul b

lemma Bound.pow (a : Bound n x C k) (m : ℕ) : Bound n (x^m) (C^m) (k*m) :=
  ⟨pow_nonneg a.nn _,(pow_le_pow_left₀ a.nn a.le m).trans_eq (by rw [mul_pow,pow_mul])⟩

lemma tests_depth {a h q : ℕ} (hn : 2 ≤ n) (ha : a ≤ h*n^q) :
    Tuples.depth a n ≤ (h+q+2)*levels n := by
  have hL : 2*n ≤ 2^levels n := Nat.le_pow_clog (by decide) _
  have hx : 2*a*n ≤ 2^(levels n+h+levels n*q) := by
    calc
      _ ≤ 2*(h*n^q)*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
      _ = (2*n*h)*n^q := by ring
      _ ≤ (2^levels n*2^h)*(2^levels n)^q :=
        Nat.mul_le_mul (Nat.mul_le_mul hL Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (levels_bound n) q)
      _ = _ := by rw [pow_add,pow_add,pow_mul]
  have hu := Nat.log_mono (b := 4) (c := 2) (by decide) (by decide) hx
  rw [Nat.log_pow (by decide)] at hu
  unfold Tuples.depth
  have hl := level_one hn
  linarith only [hu,hl,Nat.le_mul_of_pos_right h hl]

lemma depth_bound {a h q : ℕ} (hn : 2 ≤ n) (ha : a ≤ h*n^q) :
    Bound n (Tuples.depth a n) ((h:ℝ)+q+2) 1 := by
  refine ⟨by positivity,?_⟩
  rw [pow_one]
  exact_mod_cast tests_depth hn ha

#print axioms tests_depth
end KiwiLean.R412.Routing.Polylog
