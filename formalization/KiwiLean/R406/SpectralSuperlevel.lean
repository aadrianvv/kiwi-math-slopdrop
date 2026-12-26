import KiwiLean.R406.SpectralStrip

/-! A maximum principle with one-sided boundary information. The closure
of a bounded strict superlevel set stays inside the open strip, even
when the function has no continuous extension to its edges. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Scaling

namespace SpectralData

lemma strip_superlevel {F : ℂ → ℂ} {K : ℝ} (d : DifferentiableOn ℂ F (strip α))
    (edge : ∀ z : ℂ, |z.im| = α → ∀ᶠ w in 𝓝[strip α] z, (F w).re ≤ K)
    (b : Bornology.IsBounded {z ∈ strip α | K < (F z).re}) :
    ∀ z ∈ strip α, (F z).re ≤ K := by
  let U := {z ∈ strip α | K < (F z).re}
  have sub : U ⊆ strip α := fun _ h => h.1
  have inside : closure U ⊆ strip α := by
    intro z hz
    have le : |z.im| ≤ α := (closure_minimal (s := U)
      (t := {w : ℂ | |w.im| ≤ α}) (fun w hw => show |w.im| ≤ α from le_of_lt (sub hw : |w.im| < α))
      (isClosed_le Complex.continuous_im.abs continuous_const)) hz
    rcases le.eq_or_lt with q|q
    · have : NeBot (𝓝[U] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
      have L := (edge z q).filter_mono (nhdsWithin_mono z sub)
      obtain ⟨w,hw,f⟩ := ((show ∀ᶠ w in 𝓝[U] z, w ∈ U from self_mem_nhdsWithin).and L).exists
      exact (hw.2.not_ge f).elim
    exact q
  have e (z : ℂ) (hz : z ∈ frontier U) : ‖Complex.exp (F z)‖ ≤ exp K := by
    rw [Complex.norm_exp,exp_le_exp]
    by_contra! h
    have m := (strip_open α).mem_nhds (inside hz.1)
    have c := (d.differentiableAt m).continuousAt
    have g : ∀ᶠ w in 𝓝 z, K < (F w).re :=
      (Complex.continuous_re.continuousAt.comp c).eventually (lt_mem_nhds h)
    exact hz.2 (mem_interior_iff_mem_nhds.mpr (inter_mem m g))
  intro z hz
  by_contra! h
  have P : z ∈ U := ⟨hz,h⟩
  have D : DiffContOnCl ℂ (fun w => Complex.exp (F w)) U :=
    (d.cexp.mono inside).diffContOnCl
  have L := Complex.norm_le_of_forall_mem_frontier_norm_le b D e (subset_closure P)
  rw [Complex.norm_exp,exp_le_exp] at L
  exact h.not_ge L

end SpectralData
end KiwiLean.R406
