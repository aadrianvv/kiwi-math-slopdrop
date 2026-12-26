import KiwiLean.R406.SpectralSuperlevel
import KiwiLean.R406.SpectralStripBarrier

/-! Phragmén–Lindelöf for the imaginary part on the strip over the
pentagon sector. Only estimates from the inner side of each edge are
required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace SpectralData

lemma strip_one {J : ℂ → ℂ} {A K : ℝ} (ap : 0 < A) (kp : 0 < K)
    (d : DifferentiableOn ℂ J (strip α))
    (h : ∀ z ∈ strip α, (J z).re ≤ A * exp z.re)
    (edge : ∀ z : ℂ, |z.im| = α → ∀ᶠ w in 𝓝[strip α] z, (J w).re ≤ K) :
    ∀ z ∈ strip α, (J z).re ≤ K := by
  intro z hz
  by_contra! p
  let ε := ((J z).re-K)/(2*(wall z).re)
  have wp := wall_re z hz
  have ep : 0 < ε := div_pos (sub_pos.mpr p) (by positivity)
  let F w := J w - (ε:ℂ)*wall w
  have dw : Differentiable ℂ wall := by unfold wall;fun_prop
  have D : DifferentiableOn ℂ F (strip α) := d.sub (dw.differentiableOn.const_mul _)
  have E (w : ℂ) (hw : |w.im| = α) : ∀ᶠ u in 𝓝[strip α] w, (F u).re ≤ K := by
    filter_upwards [edge w hw,self_mem_nhdsWithin] with u hu su
    unfold F
    rw [Complex.sub_re,Complex.re_ofReal_mul]
    exact (sub_le_self _ (mul_pos ep (wall_re u su)).le).trans hu
  have B := strip_superlevel D E (wall_bounded ap kp ep h) z hz
  unfold F at B
  rw [Complex.sub_re,Complex.re_ofReal_mul] at B
  have L : ε*(2*(wall z).re) = (J z).re-K := div_mul_cancel₀ _ (by positivity)
  linarith

theorem strip_bound {H : ℂ → ℂ} (d : DifferentiableOn ℂ H (strip α))
    (growth : ∃ A : ℝ, 0<A ∧ ∀ z ∈ strip α, |(H z).im| ≤ A*exp z.re)
    (edge : ∀ z : ℂ, |z.im| = α → ∀ᶠ w in 𝓝[strip α] z, |(H w).im| ≤ 4*π/5) :
    ∀ z ∈ strip α, |(H z).im| ≤ 4*π/5 := by
  obtain ⟨A,ap,h⟩ := growth
  have kp : 0 < 4*π/5 := by positivity
  intro z hz
  apply abs_le.mpr
  constructor
  · have L := strip_one ap kp (d.mul_const Complex.I) (fun u hu => by
      rw [Complex.mul_I_re];exact (neg_le_abs _).trans (h u hu)) (fun w hw => by
        filter_upwards [edge w hw] with u hu
        rw [Complex.mul_I_re]
        exact (neg_le_abs _).trans hu) z hz
    rw [Complex.mul_I_re] at L
    linarith
  have L := strip_one ap kp (d.mul_const Complex.I).neg (fun u hu => by
    rw [Pi.neg_apply,Complex.neg_re,Complex.mul_I_re,neg_neg]
    exact (le_abs_self _).trans (h u hu)) (fun w hw => by
      filter_upwards [edge w hw] with u hu
      rw [Pi.neg_apply,Complex.neg_re,Complex.mul_I_re,neg_neg]
      exact (le_abs_self _).trans hu) z hz
  rwa [Pi.neg_apply,Complex.neg_re,Complex.mul_I_re,neg_neg] at L

#print axioms strip_bound
end SpectralData
end KiwiLean.R406
