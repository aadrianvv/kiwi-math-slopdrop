import KiwiLean.R411.ChebyshevEndpoint
import Mathlib.Analysis.Calculus.MeanValue

/-! Dilation of half-line tests for (16), with the precise last-derivative
Lipschitz bound in normalized coordinates. Only values on the nonnegative
half-line enter the estimates. -/
noncomputable section
namespace KiwiLean.R411
open Spline Set

def Admissible (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (↑(n-1 : ℕ)) f ∧ (∀ x : ℝ, 0 ≤ x → |f x| ≤ 1) ∧
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    |iteratedDeriv (n-1) f x - iteratedDeriv (n-1) f y| ≤ sigma n * |x-y|

theorem admissible_of_test {n : ℕ} {f : ℝ → ℝ} (h : HalfLineTest n f) : Admissible n f :=
  ⟨h.1,h.2.1,fun x y _ _ => h.2.2 x y⟩

theorem admissible_of_deriv {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hd : ContDiff ℝ n f) (hf : ∀ x : ℝ, 0 ≤ x → |f x| ≤ 1)
    (hb : ∀ x : ℝ, 0 ≤ x → |iteratedDeriv n f x| ≤ sigma n) : Admissible n f := by
  have ht : n-1 < n := by omega
  refine ⟨hd.of_le (by exact_mod_cast ht.le), hf, ?_⟩
  have der := hd.differentiable_iteratedDeriv (n-1) (by exact_mod_cast ht)
  have bound (x : ℝ) (hx : x ∈ Ici (0:ℝ)) :
      ‖deriv (iteratedDeriv (n-1) f) x‖ ≤ sigma n := by
    rw [← iteratedDeriv_succ, Nat.sub_add_cancel hn, Real.norm_eq_abs]
    exact hb x hx
  intro x y hx hy
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_deriv_le (fun z _ => der z) bound hy hx

def stretch (n : ℕ) (F G : ℝ) : ℝ := (sigma n * F / G) ^ (1 / (n:ℝ))

def dilate (n : ℕ) (F G : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  F⁻¹ * g (stretch n F G * x)

theorem stretch_power (n k : ℕ) {F G : ℝ} (hp : 0 < F) (hq : 0 < G) :
    stretch n F G ^ k = (sigma n * F / G) ^ ((k:ℝ)/n) := by
  unfold stretch
  rw [← Real.rpow_mul_natCast (by unfold sigma; positivity)]
  congr 1
  ring

theorem dilate_deriv {n k : ℕ} {g : ℝ → ℝ} (hd : ContDiff ℝ n g)
    (hk : k ≤ n) (F G x : ℝ) :
    iteratedDeriv k (dilate n F G g) x =
      F⁻¹ * (stretch n F G ^ k * iteratedDeriv k g (stretch n F G * x)) := by
  have hc : ContDiff ℝ k g := hd.of_le (by exact_mod_cast hk)
  unfold dilate
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hc]

theorem dilate_admissible {n : ℕ} (hn : 0 < n) {F G : ℝ} (hp : 0 < F) (hq : 0 < G)
    {g : ℝ → ℝ} (hd : ContDiff ℝ n g)
    (hf : ∀ x : ℝ, 0 ≤ x → |g x| ≤ F)
    (hg : ∀ x : ℝ, 0 ≤ x → |iteratedDeriv n g x| ≤ G) :
    Admissible n (dilate n F G g) := by
  have hs : 0 < sigma n := by unfold sigma; positivity
  have ht : 0 < stretch n F G := by unfold stretch; positivity
  apply admissible_of_deriv hn
  · exact contDiff_const.mul (hd.comp (contDiff_const.mul contDiff_id))
  · intro x hx
    rw [dilate, abs_mul, abs_of_pos (inv_pos.mpr hp)]
    exact (mul_le_mul_of_nonneg_left (hf _ (mul_nonneg ht.le hx)) (inv_pos.mpr hp).le).trans
      (inv_mul_cancel₀ hp.ne').le
  · intro x hx
    rw [dilate_deriv hd le_rfl, stretch_power n n hp hq, div_self (by positivity : (n:ℝ) ≠ 0),
      Real.rpow_one, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp), abs_of_pos (by positivity : 0 < sigma n * F / G)]
    calc
      _ ≤ F⁻¹ * (sigma n * F / G * G) := by
        gcongr
        exact hg _ (mul_nonneg ht.le hx)
      _ = _ := by field_simp

theorem dilate_at_zero {n k : ℕ} (hk : k ≤ n) {F G : ℝ} (hp : 0 < F) (hq : 0 < G)
    {g : ℝ → ℝ} (hd : ContDiff ℝ n g) :
    |iteratedDeriv k (dilate n F G g) 0| =
      (sigma n) ^ ((k:ℝ)/n) * |iteratedDeriv k g 0| /
        (F ^ (1 - (k:ℝ)/n) * G ^ ((k:ℝ)/n)) := by
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [dilate_deriv hd hk, mul_zero, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp),
    stretch_power n k hp hq, abs_of_pos (by positivity : 0 < (sigma n * F / G) ^ ((k:ℝ)/n)),
    Real.div_rpow (mul_pos hs hp).le hq.le, Real.mul_rpow hs.le hp.le,
    Real.rpow_sub hp, Real.rpow_one]
  field_simp

#print axioms dilate_admissible
#print axioms dilate_at_zero
end KiwiLean.R411
