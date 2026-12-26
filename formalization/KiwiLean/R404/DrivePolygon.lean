import KiwiLean.R404.DriveDistribution

/-! Continuous reconstructions from finitely many disjoint
increments. Truncating each increment protects the terminal
partial interval from the independent continuation. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace Polygon

def line (δ : ℝ) (i : ℕ) := i * δ
def clipValue (h x : ℝ) := max (min x h) (-h)
def weight (δ t : ℝ) (i : ℕ) := max (min ((t-line δ i)/δ) 1) 0

def path {m : ℕ} (h δ : ℝ) (x : Fin m → ℝ) (t : ℝ) :=
  ∑ i : Fin m, clipValue h (x i) * weight δ t i

theorem clipValue_le {h : ℝ} (hp : 0 ≤ h) (x : ℝ) : |clipValue h x| ≤ h :=
  abs_le.mpr ⟨le_max_right _ _,max_le (min_le_right _ _) (by linarith)⟩

theorem clipValue_lip (h x y : ℝ) :
    |clipValue h x - clipValue h y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  simp

theorem weight_le (δ t : ℝ) (i : ℕ) : |weight δ t i| ≤ 1 :=
  abs_le.mpr ⟨(by norm_num : -(1:ℝ) ≤ 0).trans (le_max_right _ _),
    max_le (min_le_right _ _) zero_le_one⟩

theorem weight_lip {δ : ℝ} (dp : 0 < δ) (s t : ℝ) (i : ℕ) :
    |weight δ s i - weight δ t i| ≤ |s-t|/δ := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos dp]
  simp;positivity

theorem zero {m : ℕ} (h : ℝ) {δ : ℝ} (dp : 0 < δ) (x : Fin m → ℝ) :
    path h δ x 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have low : (0-line δ i)/δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by unfold line;positivity)) dp.le
  rw [weight,max_eq_right ((min_le_left _ _).trans low),mul_zero]

theorem path_lip {m : ℕ} {h δ : ℝ} (hp : 0 ≤ h) (dp : 0 < δ) (x : Fin m → ℝ)
    (s t : ℝ) : |path h δ x s-path h δ x t| ≤ (m*h/δ)*|s-t| := by
  unfold path
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have cmp (i : Fin m) : |clipValue h (x i) * weight δ s i -
      clipValue h (x i) * weight δ t i| ≤ h*(|s-t|/δ) := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (clipValue_le hp _) (weight_lip dp s t i) (abs_nonneg _) hp
  apply (Finset.sum_le_sum (fun i _ => cmp i)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem path_cont {m : ℕ} (h δ : ℝ) (x : Fin m → ℝ) : Continuous (path h δ x) := by
  unfold path weight
  fun_prop

theorem stable {m : ℕ} {x y : Fin m → ℝ} {e : ℝ} (near : ∀ i, |x i-y i| ≤ e)
    (h δ t : ℝ) : |path h δ x t - path h δ y t| ≤ m*e := by
  unfold path
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have cmp (i : Fin m) : |clipValue h (x i) * weight δ t i -
      clipValue h (y i) * weight δ t i| ≤ e := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (weight_le _ _ _)).trans
      ((clipValue_lip _ _ _).trans (near i))
  apply (Finset.sum_le_sum (fun i _ => cmp i)).trans
  simp

end Polygon
#print axioms Polygon.path_lip

end
end KiwiLean.R404.Triangular.Drive
