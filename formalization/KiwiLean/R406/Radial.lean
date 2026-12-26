import KiwiLean.R406.ShiftOrigin
import KiwiLean.R406.ProductNorm
import KiwiLean.R406.RayOrders

/-! Modulus comparisons for entire functions of order below one with
infinitely many zeros, all on the nonnegative axis. Translating by one unit
makes the product estimates independent of the multiplicity at zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

structure Radial (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  axis : ∀ z, f z = 0 → ∃ x : ℝ, 0 ≤ x ∧ z = x
  many : Set.Infinite {z | f z = 0}
  product : ∃ E, PositiveProduct (fun z => f (z-1)) E

namespace Radial
variable {f : ℂ → ℂ} (R : Radial f)
include R

lemma base : f (-1) ≠ 0 := by
  intro h
  obtain ⟨x,hx,e⟩ := R.axis _ h
  have H := congrArg Complex.re e
  simp at H
  linarith

lemma negative {r : ℝ} (p : 0 < r) : f (-(r:ℂ)) ≠ 0 := by
  intro h
  obtain ⟨x,hx,e⟩ := R.axis _ h
  have H := congrArg Complex.re e
  simp at H
  linarith

theorem prod :
    ∃ E : ℕ → ℝ, (∀ i, 1 ≤ E i) ∧ ∀ z : ℂ,
      HasProd (fun i => 1 - (z+1) / (E i : ℂ)) (f z / f (-1)) := by
  obtain ⟨E,p⟩ := R.product
  refine ⟨E,fun i => ?_,fun z => by simpa using p.prod (z+1)⟩
  have h := (p.prod (E i)).unique (hasProd_zero_of_exists_eq_zero
    ⟨i,by rw [div_self (Complex.ofReal_ne_zero.mpr (p.pos i).ne'),sub_self]⟩)
  simp only [zero_sub,div_eq_zero_iff,R.base,or_false] at h
  obtain ⟨x,hx,e⟩ := R.axis _ h
  have H := congrArg Complex.re e
  simp at H
  linarith

omit R in
lemma factor {x : ℝ} (xp : 0 < x) (z : ℂ) :
    ‖1 - (z+1)/(x:ℂ)‖ = ‖((x-1:ℝ):ℂ)-z‖ / x := by
  have e : 1 - (z+1)/(x:ℂ) = (((x-1:ℝ):ℂ)-z)/(x:ℂ) := by
    push_cast
    have H := Complex.ofReal_ne_zero.mpr xp.ne'
    field_simp
    ring
  rw [e,norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos xp]

theorem compare {z w : ℂ} (re : w.re ≤ z.re) (nr : ‖z‖ ≤ ‖w‖) : ‖f z‖ ≤ ‖f w‖ := by
  obtain ⟨E,ep,P⟩ := R.prod
  apply (div_le_div_iff_of_pos_right (norm_pos_iff.mpr R.base)).mp
  rw [←norm_div,←norm_div]
  apply le_of_tendsto_of_tendsto (P z).norm (P w).norm
  refine Eventually.of_forall fun s => ?_
  dsimp only
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  have p := zero_lt_one.trans_le (ep i)
  rw [factor p,factor p]
  apply div_le_div_of_nonneg_right _ p.le
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have L := pow_le_pow_left₀ (norm_nonneg _) nr 2
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at L ⊢
  linarith [mul_le_mul_of_nonneg_left re (sub_nonneg.mpr (ep i))]

theorem symmetric (z : ℂ) : ‖f (conj z)‖ = ‖f z‖ :=
  le_antisymm (R.compare (by simp) (by simp)) (R.compare (by simp) (by simp))

theorem radial_power {z : ℂ} {r : ℝ} (rp : 2 ≤ r) {n : ℕ}
    (hn : ‖z‖ ≤ n * (r-1)) :
    ‖f z / f (-1)‖ ≤ ‖f (-(r:ℂ)) / f (-1)‖ ^ n := by
  obtain ⟨E,ep,P⟩ := R.prod
  apply le_of_tendsto_of_tendsto (P z).norm ((P _).norm.pow n)
  refine Eventually.of_forall fun s => ?_
  dsimp only
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  have h := ep i
  have p := zero_lt_one.trans_le h
  have xp := sub_nonneg.mpr h
  have rp' : 0 ≤ r-1 := by linarith
  rw [factor p,factor p,sub_neg_eq_add,←Complex.ofReal_add,Complex.norm_real,norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ E i-1+r)]
  have U := norm_sub_le (((E i)-1:ℝ):ℂ) z
  rw [Complex.norm_real,norm_eq_abs,abs_of_nonneg xp] at U
  rw [show (E i-1+r)/E i = 1+(r-1)/E i by field_simp;ring]
  have H := div_nonneg rp' p.le
  apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ (r-1)/E i) n)
  field_simp
  linarith

end Radial
end Scaling
end KiwiLean.R406
