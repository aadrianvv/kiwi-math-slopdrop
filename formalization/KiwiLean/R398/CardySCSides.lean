import KiwiLean.R398.CardySCModel

/-!
# The other two equilateral side lines

On each open arc the imaginary component orthogonal to the side
direction has zero derivative. Continuity supplies both ends; in
particular, the two distinct lines fix the remaining vertex.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def side (i : ℕ) (u : ℝ) : ℂ := τ^i + ↑u * (τ^i * (τ-1))

theorem tau_nonzero : τ ≠ 0 := norm_ne_zero_iff.mp (tau_unit.trans_ne one_ne_zero)
theorem tau_im : 0 < τ.im := by
  rw [τ,dir_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

theorem tangent_ne (i : ℕ) : τ^i * (τ-1) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ tau_nonzero) (sub_ne_zero.mpr tau_ne)

theorem side_line {f : ℝ → ℂ} {a b : ℝ} (ab : a < b) (hc : Continuous f)
    {d : ℂ} (dn : d ≠ 0)
    (df : ∀ t ∈ Ioo a b, ∃ r : ℝ, HasDerivAt f (↑r * d) t)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∃ r : ℝ, f x - f y = ↑r * d := by
  let g (t : ℝ) := ((f t - f y)/d).im
  have gc : Continuous g := by unfold g;fun_prop
  have gf (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g 0 t := by
    obtain ⟨r,dr⟩ := df t ht
    have dd := (dr.sub_const (f y)).div_const d
    rw [mul_div_cancel_right₀ _ dn] at dd
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t dd
  have im : ((f x - f y)/d).im = 0 := (flat ab gc.continuousOn gf hx hy).trans (by simp [g])
  refine ⟨((f x-f y)/d).re,?_⟩
  apply (div_eq_iff dn).mp
  exact Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im,im])

variable {b c t : ℝ} {P : ℂ → ℂ}

theorem Primitive.first_side (p : Primitive b c P) (h : Separated b c)
    (ht : t ∈ Icc (0:ℝ) b) : ∃ r, model b c P (direction t) = side 1 r := by
  obtain ⟨r,hr⟩ := side_line h.left p.arc_cont (tangent_ne 1)
    (fun s hs => ⟨scale b c * weight b c s,by rw [pow_one];exact model_deriv (p.first h hs)⟩)
    ht (left_mem_Icc.mpr h.left.le)
  rw [p.at_A h] at hr
  refine ⟨r,?_⟩
  rw [side,pow_one]
  simpa only [pow_one] using sub_eq_iff_eq_add'.mp hr

theorem Primitive.second_side (p : Primitive b c P) (h : Separated b c)
    (ht : t ∈ Icc b c) : ∃ r, model b c P (direction t) = side 2 r := by
  obtain ⟨r,hr⟩ := side_line h.order p.arc_cont (tangent_ne 2)
    (fun s hs => ⟨scale b c * weight b c s,model_deriv (p.second h hs)⟩)
    ht (right_mem_Icc.mpr h.order.le)
  rw [model_at_C] at hr
  refine ⟨1+r,?_⟩
  rw [sub_eq_iff_eq_add'.mp hr,side,Complex.ofReal_add,Complex.ofReal_one]
  linear_combination -tau_cube

theorem Primitive.third_side (p : Primitive b c P) (h : Separated b c)
    (ht : t ∈ Icc c (2*π)) : ∃ r, model b c P (direction t) = side 0 r := by
  refine ⟨G (cross b c t),?_⟩
  rw [p.last_arc h ht,side,pow_zero,one_mul]

theorem sides_meet {r s : ℝ} (eq : side 1 r = side 2 s) : side 1 r = τ^2 := by
  have col : ((r-1:ℝ):ℂ) = ↑s * τ := by
    apply mul_right_cancel₀ (tangent_ne 1)
    rw [Complex.ofReal_sub,Complex.ofReal_one,pow_one]
    rw [side,side,pow_one] at eq
    linear_combination eq
  have im := congrArg Complex.im col
  rw [Complex.ofReal_im,Complex.im_ofReal_mul] at im
  have zero := (mul_eq_zero.mp im.symm).resolve_right tau_im.ne'
  rw [eq,zero,side,Complex.ofReal_zero,zero_mul,add_zero]

theorem Primitive.at_B (p : Primitive b c P) (h : Separated b c) :
    model b c P (direction b) = τ^2 := by
  obtain ⟨r,hr⟩ := p.first_side h (right_mem_Icc.mpr h.left.le)
  obtain ⟨s,hs⟩ := p.second_side h (left_mem_Icc.mpr h.order.le)
  exact hr.trans (sides_meet (hr.symm.trans hs))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
