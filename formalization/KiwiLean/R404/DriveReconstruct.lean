import KiwiLean.R404.DrivePolygon

/-! Every completed interval contributes the exact increment.
The possibly arbitrary value in the final, unfinished interval
changes the reconstruction by at most twice the clipping level. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace Polygon

theorem next (δ : ℝ) (i : ℕ) : line δ (i+1) = line δ i + δ := by
  simp [line,add_mul]

theorem reconstruct {δ h t : ℝ} (dp : 0 < δ) (hp : 0 ≤ h) (tp : 0 ≤ t)
    {g : ℝ → ℝ} (zero : g 0 = 0)
    (bound : ∀ s v : ℝ, 0 ≤ s → s ≤ v → v ≤ t → v-s ≤ δ → |g v-g s| ≤ h)
    {m : ℕ} (x : Fin m → ℝ)
    (fit : ∀ i, line δ (i.val+1) ≤ t → x i = g (line δ (i.val+1)) - g (line δ i)) :
    |path h δ x t - g (min t (line δ m))| ≤ 2*h ∧
      (line δ m ≤ t → path h δ x t = g (line δ m)) := by
  induction m with
  | zero =>
    simp [path,line,min_eq_right tp,zero,hp]
  | succ m ih =>
    let y := fun i : Fin m => x i.castSucc
    obtain ⟨error,exactOn⟩ := ih y (fun i => fit i.castSucc)
    have step : path h δ x t = path h δ y t +
        clipValue h (x (Fin.last m)) * weight δ t m := by
      unfold path
      rw [Fin.sum_univ_castSucc]
      rfl
    have low : 0 ≤ line δ m := by unfold line;positivity
    have next_le : line δ m < line δ (m+1) := by rw [next];linarith
    by_cases full : line δ (m+1) ≤ t
    · have e := fit (Fin.last m) full
      change x (Fin.last m) = g (line δ (m+1)) - g (line δ m) at e
      have b : |x (Fin.last m)| ≤ h := by
        rw [e]
        exact bound _ _ low next_le.le full (by rw [next];linarith)
      have clip : clipValue h (x (Fin.last m)) = x (Fin.last m) := by
        rw [clipValue,min_eq_left (abs_le.mp b).2,max_eq_left (abs_le.mp b).1]
      have one : weight δ t m = 1 := by
        rw [next] at full
        rw [weight,min_eq_right ((le_div_iff₀ dp).mpr (by linarith)),max_eq_left zero_le_one]
      rw [step,exactOn (next_le.le.trans full),clip,one,e,mul_one,show g (line δ m) + (g (line δ (m+1)) - g (line δ m)) = g (line δ (m+1)) by ring,
        min_eq_right full,sub_self,abs_zero]
      exact ⟨by positivity,fun _ => rfl⟩
    refine ⟨?_,fun a => (full a).elim⟩
    rw [step,min_eq_left (le_of_not_ge full)]
    rcases le_total t (line δ m) with early|late
    · have off : weight δ t m = 0 := max_eq_right
        ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr early) dp.le))
      rw [off,mul_zero,add_zero]
      rwa [min_eq_left early] at error
    rw [exactOn late,add_sub_right_comm]
    have close := bound _ _ low late le_rfl (by rw [next] at full;linarith)
    rw [abs_sub_comm] at close
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [close,mul_le_of_le_one_right (abs_nonneg (clipValue h (x (Fin.last m))))
      (weight_le δ t m),clipValue_le hp (x (Fin.last m))]

end Polygon
#print axioms Polygon.reconstruct

end
end KiwiLean.R404.Triangular.Drive
