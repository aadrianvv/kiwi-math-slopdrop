import KiwiLean.R406.ProductDilation
import KiwiLean.R406.FactorQuantized
import KiwiLean.R406.FactorOrder

/-! Positive-dilation rigidity in the ray class at minimal exponential type. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

structure PositivePentagon (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  equation : Pentagon g
  zeros : ∀ z, g z = 0 → ∃ x : ℝ, 0 < x ∧ z = x
  many : Set.Infinite {z | g z = 0}
  growth : MinimalType g

namespace PositivePentagon
variable {g f : ℂ → ℂ}

theorem product (p : PositivePentagon g) :
    ∃ E, PositiveProduct g E ∧ Quantized E ∧ g 0 = ↑(-(1+sqrt 5)/2 : ℝ) := by
  obtain ⟨E,ep,m,s,pr⟩ := positive_genus_zero p.entire p.zeros p.many p.growth
  have P : PositiveProduct g E := ⟨ep,m,s,pr⟩
  obtain ⟨e,sm,q⟩ := P.quantization p.equation p.entire
  exact ⟨E,P,⟨ep,sm,s,q⟩,e⟩

theorem unique (p : PositivePentagon g) (q : PositivePentagon f) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, g (c * z) = f z := by
  obtain ⟨E,P,u,e⟩ := p.product
  obtain ⟨F,Q,v,d⟩ := q.product
  exact P.dilation Q p.equation.nonzero (e.trans d.symm) u v

theorem count_bound (p : PositivePentagon g) :
    ∃ (E : ℕ → ℝ) (b C : ℝ), StrictMono E ∧
      (∀ z : ℂ, g z = 0 ↔ ∃ n, z = (E n:ℂ)) ∧ 0 < b ∧ 0 < C ∧ UnitMoment phaseDensity b ∧
      ∀ r : ℝ, 0 < r → |(∑' i, if E i ≤ r then (1:ℝ) else 0) - C * r^b| ≤ 5/7 := by
  obtain ⟨E,P,u,-⟩ := p.product
  obtain ⟨b,C,bp,cp,hb,bd⟩ := u.asymptotic
  refine ⟨E,b,C,u.strict,P.root_iff p.equation,bp,cp,hb,fun r hr => ?_⟩
  simpa only [count,exp_log hr,rpow_def_of_pos hr,mul_comm b] using bd (log r)

#print axioms unique
#print axioms count_bound
end PositivePentagon
end KiwiLean.R406
