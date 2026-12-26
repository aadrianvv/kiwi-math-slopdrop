import KiwiLean.S0003.Equilibrium
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! Construct a minimizing potential in the energy space. Completeness
is needed only for the image of the affine trace constraint, so this
argument applies to seminorms on the original form domain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh
open Set
open scoped RealInnerProductSpace
variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Q : Form F} {K : Submodule ℝ F}

def gradients (Q : Form F) (K : Submodule ℝ F) (D : F →ₗ[ℝ] H) :=
  D '' {v | Q.one - v ∈ K ∧ Q.mean v = 0}

lemma convex_gradients (D : F →ₗ[ℝ] H) : Convex ℝ (gradients Q K D) := by
  rintro _ ⟨v,⟨hv,mv⟩,rfl⟩ _ ⟨w,⟨hw,mw⟩,rfl⟩ a b _ _ sum
  refine ⟨a • v + b • w,⟨?_,?_⟩,by rw [map_add,map_smul,map_smul]⟩
  · have L := K.add_mem (K.smul_mem a hv) (K.smul_mem b hw)
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,sum,one_smul] at L
    exact L
  rw [map_add,map_smul,map_smul,mv,mw,smul_zero,smul_zero,add_zero]

theorem minimizing_potential (D : F →ₗ[ℝ] H) (energy : ∀ f, Q.energy f = ‖D f‖^2)
    (complete : IsComplete (gradients Q K D)) (h : admissible Q K) :
    ∃ v, Q.one - v ∈ K ∧ Q.mean v = 0 ∧ Q.energy v = capacity Q K := by
  obtain ⟨f,hf,mf⟩ := h
  have ne : (gradients Q K D).Nonempty := ⟨D f, f, ⟨hf,mf⟩,rfl⟩
  obtain ⟨_,⟨v,⟨hv,mv⟩,rfl⟩,minim⟩ :=
    exists_norm_eq_iInf_of_complete_convex ne complete (convex_gradients D) 0
  refine ⟨v,hv,mv,le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨Q.energy f,f,hf,mf,rfl⟩ ?_
    rintro _ ⟨w,hw,mw,rfl⟩
    let W : gradients Q K D := ⟨D w, w, ⟨hw,mw⟩,rfl⟩
    have I : ‖(0:H) - D v‖ ≤ ‖(0:H) - W.val‖ :=
      minim.le.trans (ciInf_le ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩ W)
    simp only [zero_sub,norm_neg] at I
    rw [energy,energy]
    exact pow_le_pow_left₀ (norm_nonneg _) I 2
  refine csInf_le ⟨0,?_⟩ ⟨v,hv,mv,rfl⟩
  rintro _ ⟨w,_,_,rfl⟩
  exact Q.nn w

end KiwiLean.S0003.Rayleigh
