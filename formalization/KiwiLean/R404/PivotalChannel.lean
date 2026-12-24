import KiwiLean.R404.PivotalAxis

/-! # A controlled channel to a boundary arc

A straight segment in the chart joins a short leg to a crosscut.
The whole channel remains well inside its assigned half-plane, and
any near-boundary visit must be close to the prescribed endpoint. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

variable {V : Set Site} (D : DiskMap V)

structure Controlled (d b : ℂ) (h M : ℝ) (z : ℂ) : Prop where
  inside : ‖z‖ ≤ 1
  side : h ≤ along d z
  target : dist z b ≤ 4*(1-‖z‖)+h
  size : ‖D.map z‖ ≤ 2*accessBound M h

theorem channel {M h : ℝ} (top : radius V ≤ M) (hp : 0 < h) (hs : h ≤ 1)
    {d b u : ℂ} (du : ‖d‖ = 1) (bu : ‖b‖ = 1) (face : 2*h ≤ along d b)
    (us : ‖u‖ ≤ 1/10) (direction : h ≤ along d u) :
    ∃ K : Set ℂ, IsPreconnected K ∧ u ∈ K ∧ (∃ z ∈ K, ‖z‖ = 1) ∧
      ∀ z ∈ K, Controlled D d b h M z := by
  obtain ⟨l,hl,L,conn,start,⟨z,hz,hit⟩,ok⟩ := short_access D top hp hs bu
  have side (w : ℂ) (near : dist w b = l) : h ≤ along d w := by
    have le := along_dist du b w
    rw [dist_comm,near] at le
    linarith only [face,le,hp,hl.2]
  let w := ray b l
  have wn : ‖w‖ = 1-l := ray_norm bu (by linarith only [hl.2,hs])
  have wd : dist w b = l := ray_dist bu ((accessDepth_pos hp).trans hl.1)
  have joined := (convex_segment u w).isPreconnected.union w
    (right_mem_segment ℝ u w) start conn
  refine ⟨segment ℝ u w ∪ L,joined,Or.inl (left_mem_segment ℝ u w),
    ⟨z,Or.inr hz,hit⟩,?_⟩
  intro y hy
  rcases hy with ⟨a,t,ap,tp,eq,rfl⟩|hy
  · have size : ‖a • u + t • w‖ ≤ a*(1/10)+t*(1-l) := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ap,
        abs_of_nonneg tp,wn]
      exact add_le_add_left (mul_le_mul_of_nonneg_left us ap) _
    have interior : ‖a • u + t • w‖ ≤ 1-accessDepth h := by
      linarith only [size,eq,ap,mul_le_mul_of_nonneg_left hl.1.le tp,
        mul_le_mul_of_nonneg_left ((accessDepth_le hp).trans (show h/8 ≤ 1/8 by linarith)) ap,
        congrArg (fun x => x*accessDepth h) eq]
    have bp := accessBound_pos (h := h) (D.pos.trans_le top)
    refine ⟨by linarith only [interior,accessDepth_pos hp],?_,?_,
      (bounded_interior D top hp interior).trans (by linarith only [bp])⟩
    · rw [along_add,along_smul,along_smul]
      linarith only [mul_le_mul_of_nonneg_left direction ap,
        mul_le_mul_of_nonneg_left (side w wd) tp,congrArg (fun x => x*h) eq]
    have distu : dist u b ≤ 11/10 := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith only [us,bu])
    have e : a • u + t • w - b = a • (u-b) + t • (w-b) := by
      have bb := congrArg (fun x : ℝ => x • b) eq
      rw [add_smul,one_smul] at bb
      calc
        _ = a • u + t • w - (a • b + t • b) := by rw [bb]
        _ = _ := by rw [smul_sub,smul_sub];abel
    rw [dist_eq_norm,e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ap,
      abs_of_nonneg tp,← dist_eq_norm,← dist_eq_norm,wd]
    linarith only [mul_le_mul_of_nonneg_left distu ap,ap,size,eq,hp,
      mul_nonneg tp ((accessDepth_pos hp).trans hl.1).le]
  obtain ⟨norm,near,bound⟩ := ok _ hy
  exact ⟨norm,side _ near,by linarith only [norm,near,hl.2,hp],bound⟩

#print axioms channel
end KiwiLean.R404.Triangular.PivotalAngle
