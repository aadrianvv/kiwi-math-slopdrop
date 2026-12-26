import KiwiLean.R406.OrderedUniqueness

/-! Reconstruction of both functions from the common phase targets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

namespace PositiveProduct
variable {g f : ℂ → ℂ} {E F : ℕ → ℝ}

theorem scaled (p : PositiveProduct g E) (q : PositiveProduct f F)
    (h : g 0 ≠ 0) (e : g 0 = f 0) {c : ℝ} (cp : 0 < c) (d : ∀ i, E i = c * F i) :
    ∀ z : ℂ, g (c * z) = f z := by
  intro z
  have H := p.prod (c * z)
  have A (i : ℕ) : 1 - (c:ℂ) * z / (E i : ℂ) = 1 - z / (F i : ℂ) := by
    rw [d,Complex.ofReal_mul,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr cp.ne')]
  simp only [A] at H
  have J := H.unique (q.prod z)
  rw [←e] at J
  exact (div_left_inj' h).mp J

theorem dilation (p : PositiveProduct g E) (q : PositiveProduct f F)
    (h : g 0 ≠ 0) (e : g 0 = f 0) (pE : Quantized E) (qF : Quantized F) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, g (c * z) = f z := by
  obtain ⟨c,cp,hc⟩ := pE.dilation qF
  exact ⟨c,cp,p.scaled q h e cp hc⟩

#print axioms dilation
end PositiveProduct
end KiwiLean.R406
