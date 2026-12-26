import KiwiLean.R406.RayOrders
import KiwiLean.R406.FactorOrder
import KiwiLean.R406.Phase

/-! Move the origin one unit to the left before taking the product.
This accommodates a zero at the original origin without choosing its multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

theorem OrderAtMost.below_shift {ρ : ℝ} {g : ℂ → ℂ}
    (o : OrderAtMost g ρ) (rp : 0 < ρ) (rs : ρ < 1)
    {w : ℂ} (wn : ‖w‖ ≤ 1) : BelowOrderOne (fun z => g (z-w)) := by
  obtain ⟨c,hc,cl⟩ := exists_between rs
  obtain ⟨d,hd,dl⟩ := exists_between cl
  obtain ⟨M,mp,B⟩ := o c hc
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr hd)).eventually (eventually_ge_atTop (M * (1+2^c))))
  refine ⟨d,max 1 R,dl,fun z hz => (B _).trans (exp_le_exp.mpr ?_)⟩
  have zp := (le_max_left _ _).trans hz
  have cp := rp.trans hc
  have L := rpow_le_rpow (norm_nonneg _)
    ((norm_sub_le z w).trans (by linarith : ‖z‖ + ‖w‖ ≤ 2*‖z‖)) cp.le
  rw [mul_rpow (by norm_num) (norm_nonneg _)] at L
  have D : M * (1+2^c) ≤ ‖z‖ ^ (d-c) := hR _ ((le_max_right _ _).trans hz)
  have H := mul_le_mul_of_nonneg_right D (rpow_nonneg (norm_nonneg z) c)
  rw [←rpow_add (by linarith : 0 < ‖z‖),sub_add_cancel] at H
  apply le_trans _ H
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ mp.le
  rw [add_mul,one_mul]
  exact add_le_add (one_le_rpow zp cp.le) L

theorem OrderAtMost.below {ρ : ℝ} {g : ℂ → ℂ}
    (o : OrderAtMost g ρ) (rp : 0 < ρ) (rs : ρ < 1) : BelowOrderOne g := by
  simpa only [sub_zero] using o.below_shift rp rs (w := 0) (by simp)

theorem shifted_product {ρ : ℝ} {g : ℂ → ℂ}
    (o : OrderAtMost g ρ) (rp : 0 < ρ) (rs : ρ < 1)
    (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ x : ℝ, 0 ≤ x ∧ z = x)
    (many : Set.Infinite {z | g z = 0}) :
    ∃ E, PositiveProduct (fun z => g (z-1)) E := by
  let F (z : ℂ) := g (z-1)
  have d : Differentiable ℂ F := entire.comp (differentiable_id.sub_const _)
  have ray : ∀ z, F z = 0 → ∃ x : ℝ, 0 < x ∧ z = x := by
    intro z h
    obtain ⟨x,hx,e⟩ := axis _ h
    exact ⟨x+1,by linarith,by push_cast;exact sub_eq_iff_eq_add.mp e⟩
  have fp : F 0 ≠ 0 := by
    intro h
    obtain ⟨x,xp,e⟩ := ray 0 h
    exact (Complex.ofReal_ne_zero.mpr xp.ne') e.symm
  have inf : Set.Infinite {z | F z = 0} := by
    apply (many.image (show Function.Injective (fun z : ℂ => z+1) from
      fun _ _ h => add_right_cancel h).injOn).mono
    rintro _ ⟨z,hz,rfl⟩
    simpa [F] using hz
  obtain ⟨E,p,m,s,P⟩ := positive_genus_zero d ray inf
    ((o.below_shift rp rs (w := 1) (by simp)).minimal d.continuous fp)
  exact ⟨E,p,m,s,P⟩

end KiwiLean.R406
