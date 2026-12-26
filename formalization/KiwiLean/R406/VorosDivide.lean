import KiwiLean.R406.VorosSimple
import KiwiLean.R406.FactorDivide

/-! An entire function vanishing on the prescribed sequence is divisible by its canonical product. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Fold Complex
namespace Solution
variable {ψ : ℝ → ℝ} {δ : ℝ} {E : ℕ → ℝ} (s : Solution ψ δ E)
include s

theorem divide {f : ℂ → ℂ} (d : Differentiable ℂ f) (zero : ∀ i, f (E i) = 0) :
    ∃ C : ℂ → ℂ, Differentiable ℂ C ∧ ∀ z, C z * canonical E z = f z := by
  refine Disk.divide d (canonical_entire s.pos s.sum) ⟨0,by simp [canonical]⟩ ?_
  intro w hw
  obtain ⟨i,rfl⟩ := canonical_root s.pos s.sum hw
  obtain ⟨h,dh,ne,e⟩ := s.simple i
  have b := (differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (E i:ℂ))).2
    d.differentiableOn
  have c := (differentiableOn_univ.mp b).continuous.continuousAt.div
    (dh (E i)).continuousAt ne
  refine ⟨‖dslope f (E i:ℂ) (E i) / h (E i)‖+1,?_⟩
  filter_upwards [c.norm.eventually (gt_mem_nhds (lt_add_one _)),
    (dh (E i)).continuousAt.eventually_ne ne] with z hz hn
  have a := sub_smul_dslope f (E i:ℂ) z
  rw [zero,sub_zero,smul_eq_mul] at a
  rw [e,←a,norm_mul,norm_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mp
  rw [←norm_div]
  exact le_of_lt hz

end Solution
end Voros
end KiwiLean.R406
