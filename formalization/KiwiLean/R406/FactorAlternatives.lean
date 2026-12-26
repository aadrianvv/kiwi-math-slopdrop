import KiwiLean.R406.FactorRealCase
import KiwiLean.R406.FactorSeparate

/-! The phase reduction and two-ray factorization isolate the analytic scaling input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate
open Real Scaling Continuant
namespace RayData
variable {a : ℝ} {g : ℂ → ℂ} (p : OpenGap a) (R : RayData a g)
include R p

theorem real_symmetry (scale : ∀ κ, Indicators a 2 (quadratic κ)) :
    ∀ z, g (conj z) = conj (g z) := by
  obtain ⟨c,H,unit,dH,oH,s,e⟩ := real_rotation R.growth p.order_pos p.order_lt R.entire
    R.axis R.many
  by_cases nr : c = conj c
  · intro z
    rw [e,e,s,map_mul,←nr]
  exfalso
  have nc : c ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have zero (z : ℂ) : H z = 0 ↔ g z = 0 := by rw [e,mul_eq_zero]; simp [nc]
  have axis := fun z hz => R.axis z ((zero z).mp hz)
  have many : Set.Infinite {z | H z = 0} := by simpa only [zero] using R.many
  have M : Radial H := ⟨dH,axis,many,shifted_product oH p.order_pos p.order_lt dH axis many⟩
  let q := fun z => quadratic (c+conj c) (H z)
  have dq : Differentiable ℂ q := by unfold q quadratic;fun_prop
  have oq : OrderAtMost q (sectorOrder a) :=
    (OrderAtMost.one.sub ((OrderAtMost.scalar _).mul oH)).add oH.square
  obtain ⟨w,hw⟩ := many.nonempty
  change H w = 0 at hw
  have e0 := quad_zero unit e s
  have sq : ∀ z, q (conj z) = conj (q z) := by
    intro z
    unfold q quadratic
    rw [s,map_add,map_sub,map_one,map_mul,map_add,starRingEnd_self_apply,map_pow,add_comm c]
  have qm : Set.Infinite {z | q z = 0} :=
    R.ones.mono (fun z hz => (e0 z).mpr (.inl hz))
  have rays : ∀ z, q z = 0 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t) := by
    intro z hz
    rcases (e0 z).mp hz with l|r
    · exact R.pair z l
    obtain ⟨t,tp,b⟩ := R.pair _ r
    refine ⟨t,tp,?_⟩
    rw [rot_neg] at b ⊢
    rcases b with b|b <;> apply_fun (starRingEnd ℂ) at b
    · right; simpa using b
    · left; simpa using b
  obtain ⟨C,S,oC,eq⟩ := folded p dq oq ⟨w,by simp [q,quadratic,hw]⟩ sq qm rays
  obtain ⟨L,big,main,factor⟩ := scale _ M S eq
  have sep := quad_separate (C := C) unit nr (norm_rot a) s S.axis
    (by simpa only [rot_neg] using eq)
  exact no_complex p big main factor ⟨w,hw⟩ dH oH S.entire oC (by simpa only [rot_neg] using sep) eq

theorem exceptional (one : Indicators a 1 (fun z => 1-z))
    (two : ∀ κ, Indicators a 2 (quadratic κ)) : a = α ∧ Pentagon g :=
  real_case p R one (real_symmetry p R two)

#print axioms exceptional
end RayData
end KiwiLean.R406
