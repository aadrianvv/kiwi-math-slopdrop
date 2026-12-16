import KiwiLean.R398.CardySCVelocity

/-!
# Cross-ratio on the last closed arc

Using sines of half-angles rather than cotangents removes the
singularity at the first prevertex, where the ratio tends to one.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def ss (t : ℝ) := sin (t/2)
def cross (b c t : ℝ) := ss b * ss (t-c) / (ss c * ss (t-b))
def rate (b c t : ℝ) := ss b * ss (c-b) / (2 * ss c * ss (t-b)^2)

variable {b c t : ℝ}

theorem ss_sub (x y : ℝ) : ss (x-y) = ss x * cos (y/2) - cos (x/2) * ss y := by
  rw [ss,sub_div,sin_sub];rfl

theorem ss_opposite (x : ℝ) : ss (2*π-x) = ss x := by
  rw [ss,sub_div,show 2*π/2 = π by ring,sin_pi_sub];rfl

theorem ss_deriv (x t : ℝ) :
    HasDerivAt (fun s => ss (s-x)) (cos ((t-x)/2) * (1/2)) t :=
  (((hasDerivAt_id' t).sub_const x).div_const 2).sin

theorem Separated.sb (h : Separated b c) : 0 < ss b := sine h.left (h.order.trans h.right)
theorem Separated.sc (h : Separated b c) : 0 < ss c := sine (h.left.trans h.order) h.right
theorem Separated.sbc (h : Separated b c) : 0 < ss (c-b) :=
  sine (sub_pos.mpr h.order) (by linarith [h.left,h.right])

theorem Separated.sbt (h : Separated b c) (ht : t ∈ Icc c (2*π)) : 0 < ss (t-b) :=
  sine (by linarith [h.order,ht.1]) (by linarith [h.left,ht.2])

theorem cross_left (b c : ℝ) : cross b c c = 0 := by simp [cross,ss]

theorem Separated.cross_right (h : Separated b c) : cross b c (2*π) = 1 := by
  rw [cross,ss_opposite,ss_opposite,mul_comm (ss b),div_self (mul_pos h.sc h.sb).ne']

theorem Separated.cross_compl (h : Separated b c) (ht : t ∈ Icc c (2*π)) :
    1 - cross b c t = ss (c-b) * ss t / (ss c * ss (t-b)) := by
  rw [cross,one_sub_div (mul_pos h.sc (h.sbt ht)).ne']
  apply congrArg (· / (ss c * ss (t-b)))
  rw [ss_sub,ss_sub,ss_sub]
  ring

theorem Separated.cross_range (h : Separated b c) (ht : t ∈ Ioo c (2*π)) :
    cross b c t ∈ Ioo (0:ℝ) 1 := by
  have p := mul_pos h.sc (h.sbt (Ioo_subset_Icc_self ht))
  refine ⟨div_pos (mul_pos h.sb (sine (sub_pos.mpr ht.1)
    (by linarith [ht.2,h.order,h.left]))) p,sub_pos.mp ?_⟩
  rw [h.cross_compl (Ioo_subset_Icc_self ht)]
  exact div_pos (mul_pos h.sbc (sine (h.left.trans (h.order.trans ht.1)) ht.2)) p

theorem Separated.cross_closed (h : Separated b c) (ht : t ∈ Icc c (2*π)) :
    cross b c t ∈ Icc (0:ℝ) 1 := by
  rcases ht.1.eq_or_lt with rfl|l
  · rw [cross_left];exact left_mem_Icc.mpr zero_le_one
  rcases ht.2.eq_or_lt with rfl|r
  · rw [h.cross_right];exact right_mem_Icc.mpr zero_le_one
  exact Ioo_subset_Icc_self (h.cross_range ⟨l,r⟩)

theorem Separated.cross_cont (h : Separated b c) :
    ContinuousOn (cross b c) (Icc c (2*π)) := by
  apply ContinuousOn.div (by unfold ss;fun_prop) (by unfold ss;fun_prop)
  exact fun _ ht => (mul_pos h.sc (h.sbt ht)).ne'

theorem Separated.cross_deriv (h : Separated b c) (ht : t ∈ Ioo c (2*π)) :
    HasDerivAt (cross b c) (rate b c t) t := by
  have p := h.sbt (Ioo_subset_Icc_self ht)
  have diff := ((ss_deriv c t).const_mul (ss b)).div ((ss_deriv b t).const_mul (ss c))
    (mul_pos h.sc p).ne'
  have eq : ss (c-b) = ss (t-b) * cos ((t-c)/2) - cos ((t-b)/2) * ss (t-c) := by
    convert ss_sub (t-b) (t-c) using 2;ring
  convert diff using 1
  · rfl
  unfold rate
  rw [eq]
  have pc := h.sc
  field_simp

theorem cot_gap {x : ℝ} (px : 0 < ss x) (pt : 0 < ss t) :
    cot (x/2)-cot (t/2) = ss (t-x)/(ss x*ss t) := by
  rw [ss_sub,cot_eq_cos_div_sin,cot_eq_cos_div_sin]
  unfold ss at *
  field_simp

theorem Separated.cross_match {z : Triple} (h : Separated (z 0) (z 1))
    (ht : z 2 ∈ Ioo (z 1) (2*π)) :
    cross (z 0) (z 1) (z 2) = ratio z := by
  have pt : 0 < ss (z 2) := sine (h.left.trans (h.order.trans ht.1)) ht.2
  rw [cross,ratio,C,D,B,field,field,field,cot_gap h.sc pt,cot_gap h.sb pt]
  have pb := h.sb
  have pc := h.sc
  have p := h.sbt (Ioo_subset_Icc_self ht)
  field_simp

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
