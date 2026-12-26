import KiwiLean.R033.DoubleAuxiliary

/-! If the two window heights and the free path have size at most D, a successful join forces both independent window tests below a fixed cap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def joinWidth (D : ℝ) := 2 * exp 1 * D

theorem joinWidth_nonneg {D : ℝ} (dp : 0 ≤ D) : 0 ≤ joinWidth D := by
  unfold joinWidth
  positivity

theorem joinEdge {t a : ℝ} (tp : 0 ≤ t) (ap : a ≤ 1) : exp (-1) ≤ edge t a := by
  rw [edge,exp_le_exp,neg_mul,neg_le_neg_iff]
  exact (mul_le_of_le_one_right (exp_pos _).le ap).trans (exp_le_one_iff.mpr (by linarith))

theorem joinCap_arith {D t a b x y u : ℝ} (dp : 0 ≤ D) (al : exp (-1) ≤ a)
    (bp : 0 ≤ b) (bh : b ≤ 1) (yb : |y| ≤ exteriorCap D t)
    (ub : |u| ≤ exteriorCap D t) (le : a*x + b*y + u ≤ 0) :
    x ≤ exteriorCap (joinWidth D) t := by
  have hp := exteriorCap_nonneg dp t
  have by' : -(exteriorCap D t) ≤ b*y := by
    exact (neg_le_neg (mul_le_of_le_one_left hp bh)).trans
      (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (abs_le.mp yb).1 bp)
  have pay : exp (-1) * exteriorCap (joinWidth D) t = 2 * exteriorCap D t := by
    unfold exteriorCap joinWidth
    rw [exp_neg]
    field_simp
  apply (mul_le_mul_iff_right₀ ((exp_pos _).trans_le al)).mp
  refine le_trans (b := exp (-1) * exteriorCap (joinWidth D) t) ?_
    (mul_le_mul_of_nonneg_right al (exteriorCap_nonneg (joinWidth_nonneg dp) t))
  rw [pay]
  linarith only [by',le,(abs_le.mp ub).1]

theorem joinWindow_abs (F : FBM.{0} (1/2)) {l D : ℝ} {K : ℕ} {w : Fin K → F.Ω}
    (h : reverseWindowHeight F l 0 K 0 w ≤ D) (t : ℝ) (ht : t ≤ 0) :
    |reverseWindowHistory F l 0 K w 0 (-t)| ≤ exteriorCap D t := by
  have H := reverseWindow_low F l 0 K 0 w (-t) (by simp [reverseClock,ht])
  simp only [reverseClock,Nat.cast_zero,zero_mul,sub_zero,neg_neg] at H
  exact H.trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)

theorem double_forces_cap (F : FBM.{0} (1/2)) (G : PathLaw stationary) {l D : ℝ} {K : ℕ}
    (ln : l ≤ 0) (dp : 0 ≤ D) {z : DoubleWorld F G K}
    (pass : z ∈ doublePass F G l K)
    (x : reverseWindowHeight F l 0 K 0 z.1.1 ≤ D)
    (y : reverseWindowHeight F l 0 K 0 z.1.2 ≤ D)
    (p : z.2 ∈ exteriorEnvelope G D) (q : z.2 ∈ exteriorEnvelope (reflectStationary G) D) :
    z ∈ doubleCap F G l K (joinWidth D) := by
  have gain (L : PathLaw stationary) (w : L.Ω) (e : w ∈ exteriorEnvelope L D)
      (t : ℝ) (ht : t ≤ 0) :
      |edge (-t) (exp 0) * (edge t (exp 0) * L.X t w)| ≤ exteriorCap D t := by
    have H := exteriorPerturbation_band L dp e t ht
    rw [exteriorPerturbation,abs_neg] at H
    rw [abs_mul,abs_of_pos (edge_pos ..)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (edge_at_most_one _ (exp_pos _).le)).trans H
  have small := exp_le_one_iff.mpr ln
  refine ⟨⟨?_,?_⟩,Set.mem_univ _⟩
  · intro t ht
    have h := pass t (show t ∈ Icc (- -l) (-l) by constructor <;> linarith [ht.1,ht.2])
    apply joinCap_arith dp (joinEdge (neg_nonneg.mpr ht.2) small) (edge_pos t (exp 0)).le
      (edge_at_most_one _ (exp_pos _).le) (joinWindow_abs F y t ht.2)
      (gain (reflectStationary G) z.2 q t ht.2)
    simp only [doubleRead,doubleWindow,PathLaw.path,ContinuousMap.coe_mk,reflectStationary] at h ⊢
    linarith only [h]
  · intro t ht
    have h := pass (-t) (show -t ∈ Icc (- -l) (-l) by constructor <;> linarith [ht.1,ht.2])
    apply joinCap_arith dp (joinEdge (neg_nonneg.mpr ht.2) (le_of_eq exp_zero))
      (edge_pos t (exp l)).le (edge_at_most_one _ (exp_pos _).le)
      (joinWindow_abs F x t ht.2) (gain G z.2 p t ht.2)
    simp only [doubleRead,doubleWindow,PathLaw.path,ContinuousMap.coe_mk,neg_neg] at h
    linarith only [h]

#print axioms double_forces_cap
end KiwiLean.R033
