import KiwiLean.R404.DriveODE

/-! Local reverse Euler consistency for the continuum equation, uniform
in all terminal points up to a fixed radius. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {T d s t g u ρ : ℝ} {a : ℝ → ℝ} {f : ℝ → ℂ} {z : ℂ}

theorem flow_speed (h : Solves a T z f) (dp : 0 < d) (band : d ≤ 1-‖z‖)
    (lo : 0 ≤ s) (st : s ≤ t) (hi : t ≤ T) :
    ‖f t-f s‖ ≤ 2/d*(t-s) := by
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc lo hi
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x mem => (h.2 x (sub mem)).2.mono sub)
    (fun x mem => speed (a x) dp (band.trans
      (sub_le_sub_left (h.2 x (sub (Ico_subset_Icc_self mem))).1 1))) t (right_mem_Icc.mpr st)

theorem flow_euler (h : Solves a T z f) (dp : 0 < d) (band : d ≤ 1-‖z‖)
    (lo : 0 ≤ s) (st : s ≤ t) (hi : t ≤ T) (small : 2*u ≤ d)
    (tick : t-s ≤ 2*u^2) (up : 0 ≤ u) (near : ∀ x ∈ Icc s t, |a x-g| ≤ ρ) :
    ‖f s - (f t-((t-s:ℝ):ℂ)*velocity g (f t))‖ ≤
      4*(2*u+ρ)/d^2 * (t-s) := by
  let v := velocity g (f t)
  let F := fun x : ℝ => f x-(x:ℂ)*v
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc lo hi
  have der (x : ℝ) (mem : x ∈ Icc s t) :
      HasDerivWithinAt F (velocity (a x) (f x)-v) (Icc s t) x := by
    have q : HasDerivAt (fun y : ℝ => (y:ℂ)*v) v x := by
      simpa using (hasDerivAt_id' x).ofReal_comp.mul_const v
    exact ((h.2 x (sub mem)).2.mono sub).sub q.hasDerivWithinAt
  have b (x : ℝ) (mem : x ∈ Ico s t) :
      ‖velocity (a x) (f x)-v‖ ≤ 4*(2*u+ρ)/d^2 := by
    have m := Ico_subset_Icc_self mem
    have e : ‖f x-f t‖ ≤ 2*u := by
      rw [norm_sub_rev]
      apply (flow_speed h dp band (lo.trans m.1) m.2 hi).trans
      rw [div_mul_eq_mul_div,div_le_iff₀ dp]
      nlinarith [m.1]
    apply (speed_change _ _ dp (band.trans (sub_le_sub_left (h.2 x (sub m)).1 _))
      (band.trans (sub_le_sub_left (h.2 t ⟨lo.trans st,hi⟩).1 _))).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add e (near x m)) (by norm_num)) (sq_nonneg _)
  rw [norm_sub_rev,show f t-((t-s:ℝ):ℂ)*velocity g (f t)-f s = F t-F s by
    unfold F v;push_cast;ring]
  exact norm_image_sub_le_of_norm_deriv_le_segment' der b t (right_mem_Icc.mpr st)

#print axioms flow_euler

end
end KiwiLean.R404.Triangular.Drive
