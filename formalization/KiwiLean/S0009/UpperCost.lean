import KiwiLean.S0009.Moderate
import KiwiLean.S0009.Smooth
import KiwiLean.S0009.WindowUpper

/-! The maximal one-window upper bound, with the original
threshold and a horizon-independent constant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Tilt
def upperConstant := 2*exp 4*smoothConstant*(8*contestConstant)
lemma upperConstant_pos : 0 < upperConstant := by
  have := smoothConstant_pos
  have := contestConstant_pos
  unfold upperConstant
  positivity

theorem upper_cost {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    (m n : ℕ) {y : ℝ} (p : 65536 ≤ y) (l : y ≤ 2*log n) :
    μ.real {w | shift w m ∈ MaxHit n (y*√n)} ≤ upperConstant*price y := by
  obtain ⟨V,heat,tiny,sp⟩ := moderate p l
  let h := ⌈y*√n⌉₊
  let a := h/2
  let b := h-a
  let N := ⌈y⌉₊
  have E : a+b = h := Nat.add_sub_of_le (Nat.div_le_self _ _)
  have Y : 0 < y := by linarith
  have T := V.speed_pos
  have K : y*√n*V.speed = y^2 := by linarith [congrArg (fun z => y*z) heat]
  have L : y^2 ≤ h*V.speed := by
    rw [←K]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) T.le
  have U : h*V.speed ≤ y^2+4 := by
    have H : (h:ℝ) < y*√n+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_lt_mul_of_pos_right H T]
  have D : a*V.speed ≤ h*V.speed := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.div_le_self _ _)) T.le
  have A : y^2/8 ≤ a*V.speed := by
    have G : (h:ℝ) ≤ 2*a+1 := by exact_mod_cast (show h ≤ 2*a+1 by unfold a;omega)
    nlinarith [mul_le_mul_of_nonneg_right G T.le]
  have B : y^2/8 ≤ b*V.speed := A.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show a ≤ b by unfold b a;omega)) T.le)
  have NP : (N:ℝ) < y+1 := Nat.ceil_lt_add_one Y.le
  have G : 4*(N+128:ℝ) ≤ a*V.speed := by nlinarith
  have Q : V.speed*(N+128:ℝ) ≤ 1/8 := by
    linarith [mul_le_mul_of_nonneg_left (show 8*(N+128:ℝ) ≤ y^2 by nlinarith) T.le]
  have P : 0 < a := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.cast_zero,zero_mul] at A;nlinarith)
  have R (z : ℤ) (hz : y*√n ≤ z) : (↑(a+b:ℕ):ℤ) ≤ z := by
    have Z : 0 ≤ z := by exact_mod_cast (show 0 ≤ (z:ℝ) by exact le_trans (by positivity) hz)
    have H : h ≤ z.toNat := Nat.ceil_le.mpr (by rw [←Int.cast_natCast z.toNat,Int.toNat_of_nonneg Z];exact hz)
    omega
  apply (V.maximum_upper S m n (V.smooth (by linarith : 512 ≤ y) sp B) P G Q
    (high_charge p (D.trans U)) R).trans
  rw [E]
  have H := (V.fee_bounds sp tiny heat L U).2
  have C := contestConstant_pos
  have F : contestConstant/(a*V.speed) ≤ 8*contestConstant/y^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left A C.le]
  have M := smoothConstant_pos
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left F (by positivity : 0 ≤ smoothConstant*V.speed^2/y))
    (V.fee_pos h n).le)
  unfold upperConstant price
  field_simp
  simpa only [neg_div] using H

end Tilt
end KiwiLean.S0009
