import KiwiLean.R406.VorosEdge
import KiwiLean.R406.SpectralBoundary

/-! Reflection across the middle line and the strip maximum principle bound the full phase. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Scaling

variable {E : ℕ → ℝ} (s : Solution (arc (2*α)) (π/5) E)
include s


omit s in
theorem mirror (β : ℝ) (z : ℂ) (h : ∀ i, (atom β (E i) z).im ≠ 0) :
    branch (-β) E (conj z) = conj (branch β E z) := by
  rw [branch,branch,Complex.conj_tsum]
  refine tsum_congr fun i => ?_
  have ne : (atom β (E i) z).arg ≠ π := fun k => h i (Complex.arg_eq_pi_iff.mp k).2
  rw [←Complex.log_conj _ ne]
  simp [atom,rot_neg,Complex.exp_conj]

theorem pair_conj {z : ℂ} (h : z ∈ strip α) : pair E (conj z) = conj (pair E z) := by
  have B := mirror (E:=E) (-α) z (fun i => (atom_bottom (s.pos i) h).ne')
  rw [neg_neg] at B
  rw [pair,pair,B,mirror α z (fun i => (atom_top (s.pos i) h).ne),map_add,add_comm]

theorem top_edge {w : ℂ} (e : w.im = α) :
    ∀ᶠ z in 𝓝[strip α] w, |(pair E z).im| ≤ 4*π/5 := by
  obtain ⟨m,n,L,U,b,c⟩ := radius_indices s _ (exp_pos w.re)
  filter_upwards [lower_est s e L b, (upper_est s e U c).filter_mono nhdsWithin_le_nhds]
    with z h k
  exact abs_le.mpr ⟨by linarith,k.le⟩

theorem pair_bound : ∀ z ∈ strip α, |(pair E z).im| ≤ 4*π/5 := by
  apply SpectralData.strip_bound (pair_diff s) (pair_growth s)
  intro w e
  rcases (abs_eq α_pos.le).mp e with h|h
  · exact top_edge s h
  have B : (conj w).im = α := by rw [Complex.conj_im,h,neg_neg]
  have C : Tendsto (conj : ℂ → ℂ) (𝓝[strip α] w) (𝓝[strip α] (conj w)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((Complex.continuous_conj.tendsto w).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz
    change |(conj z).im| < α
    rwa [Complex.conj_im,abs_neg]
  filter_upwards [self_mem_nhdsWithin,C.eventually (top_edge s B)] with z hz K
  rwa [pair_conj s hz,Complex.conj_im,abs_neg] at K

end Voros
end KiwiLean.R406
