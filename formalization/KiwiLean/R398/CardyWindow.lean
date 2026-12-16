import KiwiLean.R398.CardyMidBracket

/-!
# Uniform movement of Cardy's value on the test windows

The two enlarged windows are compact and contained in the smooth
chart. The displacement bound follows from a single derivative bound
on their union, without differentiating at a colliding mark.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def Test (z : Triple) : Prop := ‖z-Cardy.regular‖ ≤ 1/8 ∨ ‖z-skew‖ ≤ 1/8

theorem cot_down {x y : ℝ} (l : 0 < x) (m : x < y) (r : y < 2*π) :
    cot (y/2) < cot (x/2) := by
  have px : 0 < ss x := sine l (m.trans r)
  have py : 0 < ss y := sine (l.trans m) r
  apply sub_pos.mp
  rw [cot_gap px py]
  exact div_pos (sine (sub_pos.mpr m) (by linarith)) (mul_pos px py)

theorem Wide.chart_mem {z : Triple} (w : Wide z) : z ∈ chart := by
  have l := w.sep.left
  have m := w.sep.order
  have o := w.ordered.1
  have r := w.ordered.2
  refine ⟨?_,cot_down (l.trans m) o r,cot_down l m (o.trans r)⟩
  intro i
  fin_cases i
  · exact ⟨l,m.trans (o.trans r)⟩
  · exact ⟨l.trans m,o.trans r⟩
  · exact ⟨(l.trans m).trans o,r⟩

theorem Test.window {z : Triple} (w : Test z) : Window z :=
  w.imp (fun a => a.trans (by norm_num)) (fun a => a.trans (by norm_num))

theorem window_compact : IsCompact {z | Window z} := by
  have eq : {z | Window z} = closedBall Cardy.regular (1/4) ∪ closedBall skew (1/4) := by
    ext z
    simp only [Window,mem_ofPred_eq,Set.mem_union,mem_closedBall,dist_eq_norm]
  rw [eq]
  exact (isCompact_closedBall _ _).union (isCompact_closedBall _ _)

structure WindowBound (K : ℝ) : Prop where
  pos : 0 < K
  bound : ∀ z, Window z → ‖fderiv ℝ Phi z‖ ≤ K

theorem window_bound : ∃ K, WindowBound K := by
  have c : ContinuousOn (fderiv ℝ Phi) {z | Window z} := by
    intro z hz
    have d : ContDiffAt ℝ 1 (fderiv ℝ Phi) z :=
      (Phi_smooth (Window.wide hz).chart_mem).fderiv_right (by norm_num)
    exact d.continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := window_compact.exists_bound_of_continuousOn c
  exact ⟨max 1 K,lt_max_of_lt_left zero_lt_one,fun z hz => (hK z hz).trans (le_max_right _ _)⟩

variable {K : ℝ} {a z : Triple}

theorem WindowBound.patch (h : WindowBound K) {p : Triple}
    (inside : ∀ u ∈ closedBall p (1/4), Window u)
    (test : ‖z-p‖ ≤ 1/8) (near : ‖a-z‖ ≤ 1/8) :
    Window a ∧ |Phi a-Phi z| ≤ K*‖a-z‖ := by
  have in0 : z ∈ closedBall p (1/4) := by
    rw [mem_closedBall,dist_eq_norm]
    exact test.trans (by norm_num)
  have in1 : a ∈ closedBall p (1/4) := by
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by linarith)
  refine ⟨inside _ in1,?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall p (1/4)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun u hu => (Phi_smooth (inside u hu).wide.chart_mem).differentiableAt (by norm_num))
    (fun u hu => h.bound u (inside u hu)) in0 in1

theorem WindowBound.move (h : WindowBound K) (test : Test z) (near : ‖a-z‖ ≤ 1/8) :
    Window a ∧ |Phi a-Phi z| ≤ K*‖a-z‖ := by
  rcases test with x|x
  · exact h.patch (fun _ hu => Or.inl (by rwa [mem_closedBall,dist_eq_norm] at hu)) x near
  · exact h.patch (fun _ hu => Or.inr (by rwa [mem_closedBall,dist_eq_norm] at hu)) x near

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
