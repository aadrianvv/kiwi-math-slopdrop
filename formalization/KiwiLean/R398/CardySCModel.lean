import KiwiLean.R398.CardySCBeta

/-!
# The normalized equilateral model and the last arc

Schwarz–Christoffel is used here as an explicit holomorphic function.
The comparison argument does not require an abstract mapping theorem,
injectivity, or a boundary value hypothesis about this function.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

theorem flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (ab : a < b) (hc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f 0 t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : f x = f y := by
  obtain ⟨z,hz⟩ := Set.nonempty_Ioo.mpr ab
  have eq : EqOn f (fun _ => f z) (Ioo a b) := by
    intro w hw
    have cmp := (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hf t ht).differentiableAt)
      (C := 0) (by intro t ht;rw [(hf t ht).deriv,norm_zero]) hz hw
    rw [zero_mul] at cmp
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm cmp (norm_nonneg _)))
  have out := eq.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo ab.ne])
  exact (out hx).trans (out hy).symm

def factor (b c : ℝ) : ℂ := (τ-1) * ↑(scale b c) / base b c
def model (b c : ℝ) (P : ℂ → ℂ) (z : ℂ) := 1 + factor b c * (P z - P (direction c))

variable {b c t : ℝ} {P : ℂ → ℂ}

theorem mem_circle (t : ℝ) : direction t ∈ closedBall (0:ℂ) 1 := by
  rw [mem_closedBall,dist_zero_right,unit]

theorem Primitive.model_cont (p : Primitive b c P) :
    ContinuousOn (model b c P) (closedBall 0 1) :=
  continuousOn_const.add (continuousOn_const.mul (p.cont.sub continuousOn_const))

theorem Primitive.model_regular (p : Primitive b c P) :
    DiffContOnCl ℂ (model b c P) (ball 0 1) := by
  refine ⟨?_,by rw [closure_ball _ one_ne_zero];exact p.model_cont⟩
  intro z hz
  exact (((p.diff z hz).sub_const (P (direction c))).const_mul
    (factor b c) |>.const_add 1).differentiableAt.differentiableWithinAt

theorem Primitive.arc_cont (p : Primitive b c P) :
    Continuous (fun t => model b c P (direction t)) :=
  p.model_cont.comp_continuous (continuous_circleMap 0 1) mem_circle

theorem model_at_C (b c : ℝ) (P : ℂ → ℂ) : model b c P (direction c) = 1 := by simp [model]

theorem model_deriv {v : ℂ} (d : HasDerivAt (fun s => P (direction s))
    (↑(weight b c t) * (base b c * v)) t) :
    HasDerivAt (fun s => model b c P (direction s))
      (↑(scale b c * weight b c t) * (v * (τ-1))) t := by
  have eq : ↑(scale b c * weight b c t) * (v * (τ-1)) =
      factor b c * (↑(weight b c t) * (base b c * v)) := by
    rw [Complex.ofReal_mul,factor]
    field_simp [base_ne]
  rw [eq]
  exact (((d.sub_const (P (direction c))).const_mul (factor b c)).const_add 1)

theorem Primitive.last_arc (p : Primitive b c P) (h : Separated b c) (ht : t ∈ Icc c (2*π)) :
    model b c P (direction t) = 1 + ↑(G (cross b c t)) * (τ-1) := by
  let f (s : ℝ) := model b c P (direction s) - (1 + ↑(G (cross b c s)) * (τ-1))
  have gc := G_cont.comp h.cross_cont (fun _ hu => h.cross_closed hu)
  have hc : ContinuousOn f (Icc c (2*π)) :=
    p.arc_cont.continuousOn.sub (continuousOn_const.add
      ((Complex.continuous_ofReal.comp_continuousOn gc).mul continuousOn_const))
  have df (u : ℝ) (hu : u ∈ Ioo c (2*π)) : HasDerivAt f 0 u := by
    have d := model_deriv (b := b) (c := c) (v := 1) (by rw [mul_one];exact p.third h hu)
    rw [one_mul] at d
    have v := ((h.G_cross_deriv hu).ofReal_comp.mul_const (τ-1)).const_add 1
    have cmp := d.sub v
    rw [sub_self] at cmp
    exact cmp
  apply sub_eq_zero.mp
  exact (flat h.right hc df ht (left_mem_Icc.mpr h.right.le)).trans
    (by simp [f,cross_left,G_zero,model_at_C])

theorem Primitive.at_A (p : Primitive b c P) (h : Separated b c) :
    model b c P (direction 0) = τ := by
  have e := p.last_arc h (right_mem_Icc.mpr h.right.le)
  rw [h.cross_right,G_one,Complex.ofReal_one,one_mul,
    show direction (2*π) = direction 0 by simpa only [zero_add] using periodic 0] at e
  rw [e];ring

theorem Primitive.match_phi {z : Triple} (p : Primitive (z 0) (z 1) P)
    (h : Separated (z 0) (z 1)) (ht : z 2 ∈ Ioo (z 1) (2*π)) :
    model (z 0) (z 1) P (direction (z 2)) = 1 + ↑(Phi z) * (τ-1) := by
  rw [p.last_arc h (Ioo_subset_Icc_self ht),h.cross_match ht,Phi]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
