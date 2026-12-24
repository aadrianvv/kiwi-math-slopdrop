import KiwiLean.S0005.ConeForced
import KiwiLean.S0005.CutInitial

/-! # The trace has small terminal pieces lying inside a wedge -/
noncomputable section
namespace KiwiLean.S0005.Ends
open MeasureTheory Set Metric Cut
set_option autoImplicit false

theorem cone_tail {w : PathSpace} {K : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ t ∈ Ioo (0:ℝ) 1, t < δ ∧
      divides (fun u => reverse readPath u w) t ∧
      ∀ u ∈ Icc 0 t, wedge K (reverse readPath t w - reverse readPath u w)) :
    ConeTail K w := by
  intro ε pos
  obtain ⟨δ,dp,bd⟩ := Metric.continuousAt_iff.mp
    (w.continuous.continuousAt (x:=1)) ε pos
  obtain ⟨t,ht,small,d,g⟩ := h δ dp
  let s : unitInterval := ⟨1-t,by constructor <;> linarith [ht.1,ht.2]⟩
  have se : 1 - (s:ℝ) = t := sub_sub_cancel _ _
  have sl : s < 1 := show 1-t < 1 by linarith [ht.1]
  have sp : 0 < s := show (0:ℝ) < 1-t by linarith [ht.2]
  have e (x : unitInterval) : reverse readPath (1-x) w = readPath 1 w - w x := by
    unfold reverse
    rw [sub_sub_cancel]
    simp only [readPath,projIcc_val]
  have c (u v : unitInterval) (us : u ≤ s) (sv : s ≤ v) (eq : w u = w v) :
      u = s ∧ v = s := by
    have a : (u:ℝ) ≤ 1-t := us
    have b : 1-t ≤ (v:ℝ) := sv
    have p := d (1-v) ⟨sub_nonneg.mpr v.2.2,by linarith⟩
      (1-u) ⟨by linarith,sub_le_self _ u.2.1⟩ (by simp only [e,eq])
    exact ⟨Subtype.ext (show (u:ℝ) = 1-t by linarith [p.2]),
      Subtype.ext (show (v:ℝ) = 1-t by linarith [p.1])⟩
  refine ⟨w '' Iic s,w '' Ici s,w s,
    (isClosed_Iic.isCompact.image w.continuous).isClosed,
    (isClosed_Ici.isCompact.image w.continuous).isClosed,?_,?_,?_,?_,?_,?_⟩
  · rw [← image_union,Iic_union_Ici,image_univ]
  · ext y
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,⟨v,hv,a⟩⟩
      exact congrArg w (c u v hu hv a.symm).1
    rintro rfl
    exact ⟨⟨s,self_mem_Iic,rfl⟩,⟨s,self_mem_Ici,rfl⟩⟩
  · refine ⟨⟨0,sp.le,rfl⟩,?_⟩
    rintro ⟨v,hv,a⟩
    exact sp.ne (c _ _ sp.le hv a.symm).1
  · refine ⟨⟨1,sl.le,rfl⟩,?_⟩
    rintro ⟨u,hu,a⟩
    exact sl.ne' (c _ _ hu sl.le a).2
  · rintro _ ⟨u,hu,rfl⟩
    apply bd
    change dist (u:ℝ) (1:ℝ) < δ
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr u.2.2)]
    linarith [show (s:ℝ) ≤ u from hu]
  rintro _ ⟨u,hu,rfl⟩
  have y := g (1-u) ⟨sub_nonneg.mpr u.2.2,by linarith [show (s:ℝ) ≤ u from hu]⟩
  rw [← se,e,e,sub_sub_sub_cancel_left] at y
  exact y

#print axioms cone_tail
end KiwiLean.S0005.Ends
