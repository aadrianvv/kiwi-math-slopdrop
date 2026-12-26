import KiwiLean.R404.DriveGrid
import KiwiLean.R404.DriveMaximal
import KiwiLean.R404.DriveTip

/-! Uniform modulus of continuity in probability for the uncompleted
tip lift. The bound controls every real time, including the clock jumps. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical
variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

def bad (T : ℕ) (h δ : ℝ) :=
  {ω | ∃ x ∈ Icc (0:ℝ) T, ∃ y ∈ Icc (0:ℝ) T,
    |x-y| ≤ δ ∧ h ≤ |driver P ω x - driver P ω y|}

def alarm (h : ℝ) (k i : ℕ) :=
  excursion P (cell k i) (cell k i+2*width k) 1 (h/2) ∪
  excursion P (cell k i) (cell k i+2*width k) (-1) (h/2)

theorem covered (T : ℕ) (h : ℝ) {k : ℕ} (kp : 0 < k) :
    bad P T h (width k) ⊆ ⋃ i : Fin ((T+1)*k^2), alarm P h k i := by
  rintro ω ⟨x,hx,y,hy,close,high⟩
  obtain ⟨i,u,v⟩ := grid_cover kp hx.1 hx.2 hy.1 close
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  by_cases a : h/2 ≤ |driver P ω x - driver P ω (cell k i)|
  · exact excursion_or P u.1 u.2 a
  apply excursion_or P v.1 v.2
  have b := abs_sub_le (driver P ω x) (driver P ω (cell k i)) (driver P ω y)
  rw [abs_sub_comm (driver P ω (cell k i))] at b
  linarith

theorem alarm_bound (fin : U.Finite) {k : ℕ} (kp : 0 < k) (fine : Fine A k ε)
    (h : ℝ) (i : ℕ) : (crit).real (alarm P h k i) ≤ 2*Real.exp (-(k:ℝ)*(h/2)+65) := by
  have p := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k)
    (show 0 ≤ mesh ε by unfold mesh; positivity)) fine.small 2
  have e : 32*(k:ℝ)^2*(2*width k+2*mesh ε^2) = 64 + 64*((k:ℝ)*mesh ε)^2 := by
    unfold width
    field_simp
    ring
  have cost : 32*(k:ℝ)^2*(cell k i+2*width k-cell k i+2*mesh ε^2) ≤ 65 := by
    rw [add_sub_cancel_left,e]
    linarith
  have price := fun v vp => (excursion_bound P (cell k i) (cell k i+2*width k) fin fine
    (v:=v) vp (le_add_of_nonneg_right (by unfold width; positivity)) (h/2)).trans
      (Real.exp_le_exp.mpr (add_le_add le_rfl cost))
  rw [two_mul]
  exact (measureReal_union_le ..).trans (add_le_add (price 1 (by simp)) (price (-1) (by simp)))

theorem grid_bound (fin : U.Finite) {k : ℕ} (kp : 0 < k) (fine : Fine A k ε)
    (T : ℕ) (h : ℝ) : (crit).real (bad P T h (width k)) ≤ grid_cost T h k := by
  apply ((measureReal_mono (covered P T h kp)).trans (measureReal_iUnion_fintype_le _)).trans
  refine (Finset.sum_le_sum (fun (i : Fin ((T+1)*k^2)) _ => alarm_bound P fin kp fine h i)).trans_eq ?_
  simp [grid_cost]

#print axioms grid_bound

end
end KiwiLean.R404.Triangular.Drive
