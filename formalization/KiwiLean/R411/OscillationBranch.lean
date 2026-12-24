import KiwiLean.R411.OscillationDensity

/-! # Transporting a monotone branch of the Karlin phase

Only the forward change of variables is differentiated. The inverse
is used pointwise to define the density, even at a stationary end. -/
noncomputable section
namespace KiwiLean.R411.Oscillation
open MeasureTheory Set Real Function
open scoped Classical

structure Branch (θ v : ℝ → ℝ) (a b m : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ b
  image : θ '' Ioo a b = Ioo 0 m
  inj : InjOn θ (Ioo a b)
  der : ∀ x ∈ Ioo a b, HasDerivAt θ (v x) x
  nz : ∀ x ∈ Ioo a b, v x ≠ 0
  mono : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, θ x ≤ θ y → √x * |v x| ≤ √y * |v y|

def jac (v : ℝ → ℝ) (x : ℝ) := (√x * |v x|)⁻¹
def density (θ v : ℝ → ℝ) (a b m : ℝ) :=
  (Ioo 0 m).indicator (fun s => jac v (invFunOn θ (Ioo a b) s))

namespace Branch
variable {θ v : ℝ → ℝ} {a b m B : ℝ} (h : Branch θ v a b m)
include h

theorem density_apply {x : ℝ} (hx : x ∈ Ioo a b) :
    density θ v a b m (θ x) = jac v x := by
  have H := h.image ▸ (mem_image_of_mem θ hx : θ x ∈ θ '' Ioo a b)
  unfold density
  rw [indicator_of_mem H,h.inj.leftInvOn_invFunOn hx]

theorem density_pos (s : ℝ) : 0 ≤ density θ v a b m s := by
  by_cases hs : s ∈ Ioo 0 m
  · rw [← h.image] at hs
    obtain ⟨x,hx,rfl⟩ := hs
    rw [h.density_apply hx,jac]
    positivity
  · exact (indicator_of_notMem hs _).ge

theorem decreasing : AntitoneOn (density θ v a b m) (Ioi 0) := by
  intro s hs t _ st
  by_cases ht : t ∈ Ioo 0 m
  · have hs' : s ∈ Ioo 0 m := ⟨hs,st.trans_lt ht.2⟩
    rw [← h.image] at hs' ht
    obtain ⟨x,hx,rfl⟩ := hs'
    obtain ⟨y,hy,rfl⟩ := ht
    rw [h.density_apply hx,h.density_apply hy,jac,jac]
    have x0 := h.pos.trans hx.1
    have vx := abs_pos.mpr (h.nz x hx)
    exact inv_anti₀ (by positivity) (h.mono x hx y hy st)
  · rw [density,indicator_of_notMem ht]
    exact h.density_pos _

theorem transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (x : ℝ) (hx : x ∈ Ioo a b) :
    |v x| • (density θ v a b m (θ x) • g (θ x)) = (√x)⁻¹ • g (θ x) := by
  rw [h.density_apply hx,smul_smul,jac,mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr (h.nz x hx)),one_mul]

theorem density_integrable (B : ℝ) : IntegrableOn (density θ v a b m) (Ioc 0 B) := by
  suffices hi : IntegrableOn (density θ v a b m) (Ioo 0 m) by
    have he : (Ioo 0 m).indicator (density θ v a b m) = density θ v a b m := by
      simp [density,indicator_indicator]
    exact (he ▸ (integrable_indicator_iff measurableSet_Ioo).mpr hi :
      Integrable (density θ v a b m)).integrableOn
  rw [← h.image,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (h.der x hx).hasDerivWithinAt) h.inj]
  have cont : ContinuousOn (fun x : ℝ => (√x)⁻¹) (Icc a b) :=
    continuous_sqrt.continuousOn.inv₀ (fun x hx => (sqrt_pos.mpr (h.pos.trans_le hx.1)).ne')
  refine (cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro x hx
  simpa only [smul_eq_mul,mul_one] using (h.transport (fun _ => (1:ℝ)) x hx).symm

theorem integral_eq (hB : m ≤ B) :
    (∫ s in Ioc 0 B, density θ v a b m s • wave s) =
      ∫ x in Ioo a b, (√x)⁻¹ • wave (θ x) := by
  have cut : Ioc 0 B ∩ Ioo 0 m = Ioo 0 m :=
    inter_eq_self_of_subset_right (fun _ h => ⟨h.1,h.2.le.trans hB⟩)
  have he : (fun s => density θ v a b m s • wave s) =
      (Ioo 0 m).indicator (fun s => density θ v a b m s • wave s) := by
    funext x
    by_cases hx : x ∈ Ioo 0 m <;> simp [density,hx]
  rw [he,setIntegral_indicator measurableSet_Ioo,cut,← h.image,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x hx => (h.der x hx).hasDerivWithinAt) h.inj]
  exact setIntegral_congr_fun measurableSet_Ioo (h.transport wave)

end Branch
end KiwiLean.R411.Oscillation
