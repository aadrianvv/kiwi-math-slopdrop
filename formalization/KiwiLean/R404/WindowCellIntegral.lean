import KiwiLean.R404.AffineWindowTests
import KiwiLean.R404.WindowTestLimits

/-! R404 §5: the affine cell sum is the actual tent integral of an
interpolated window profile whenever the selected cells contain the tent. -/

open Filter MeasureTheory Set Finset
open scoped Topology BoundedContinuousFunction

namespace KiwiLean.R404

theorem floor_on_cell {M : ℝ} (hM : 0 < M) {k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico ((k : ℝ)/M) (((k+1 : ℕ) : ℝ)/M)) :
    ⌊M*x⌋₊ = k := by
  have lo : (k : ℝ) ≤ M*x := by simpa [mul_comm] using (div_le_iff₀ hM).mp hx.1
  have hi : M*x < ((k+1 : ℕ) : ℝ) := by simpa [mul_comm] using (lt_div_iff₀ hM).mp hx.2
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt (Nat.cast_nonneg k |>.trans lo)).mpr hi))
    (Nat.le_floor lo)

theorem affineTest_eq_windowTentIntegral {a b M C : ℝ} (hab : a ≤ b) (hM : 0 < M)
    {m n : ℕ} (hmn : m ≤ n) (q : ℕ → ℝ) (z : WindowTent a b)
    (F : Icc a b →ᵇ ℝ) (actual : ∀ x : Icc a b, F x = flooredInterpolation M C 0 q x)
    (left : a ≤ (m : ℝ)/M) (right : (n : ℝ)/M ≤ b)
    (cover : Metric.closedBall z.1.1 z.1.2 ⊆ Icc ((m : ℝ)/M) ((n : ℝ)/M)) :
    affineTest M C (Finset.Ico m n) q (tent z.1.1 z.1.2) = windowTentIntegral hab z F := by
  let t (i : ℕ) := (i : ℝ)/M
  let f (x : ℝ) := tent z.1.1 z.1.2 x * F (projIcc a b hab x)
  have tf : Monotone t := fun i j h => div_le_div_of_nonneg_right (by exact_mod_cast h) hM.le
  have cf : Continuous f :=
    (tent_lipschitz _ _).continuous.mul (F.continuous.comp continuous_projIcc)
  have cell (k : ℕ) (hk : k ∈ Finset.Ico m n) :
      (∫ x in t k..t (k+1), gridCell M C 0 q k x * tent z.1.1 z.1.2 x) =
        ∫ x in t k..t (k+1), f x := by
    have kab := tf (Nat.le_succ k)
    rw [intervalIntegral.integral_of_le kab, intervalIntegral.integral_of_le kab,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ico
    intro x hx
    have incl : x ∈ Icc a b :=
      ⟨left.trans ((tf (Finset.mem_Ico.mp hk).1).trans hx.1),
       hx.2.le.trans ((tf (Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2)).trans right)⟩
    rw [show f x = tent z.1.1 z.1.2 x * F (projIcc a b hab x) from rfl,
      projIcc_of_mem hab incl, actual, flooredInterpolation, floor_on_cell hM hx, mul_comm]
  have van (x : ℝ) (hx : x ∉ Icc (t m) (t n)) : f x = 0 := by
    have far : ¬ dist x z.1.1 ≤ z.1.2 := fun h => hx (cover (Metric.mem_closedBall.mpr h))
    simp [f,tent,max_eq_left (sub_nonpos.mpr (le_of_not_ge far))]
  change (∑ k ∈ Finset.Ico m n, ∫ x in t k..t (k+1),
                gridCell M C 0 q k x * tent z.1.1 z.1.2 x) =
    ∫ x in Icc a b, f x
  calc
    _ = ∑ k ∈ Finset.Ico m n, ∫ x in t k..t (k+1), f x := sum_congr rfl cell
    _ = ∫ x in t m..t n, f x := intervalIntegral.sum_integral_adjacent_intervals_Ico
      hmn (fun k _ => cf.intervalIntegrable (t k) (t (k+1)))
    _ = ∫ x, f x := by
      rw [intervalIntegral.integral_of_le (tf hmn), ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero van
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b) (f := f) (fun x hx =>
      van x (fun h => hx ⟨left.trans h.1,h.2.trans right⟩))).symm

#print axioms affineTest_eq_windowTentIntegral

end KiwiLean.R404
