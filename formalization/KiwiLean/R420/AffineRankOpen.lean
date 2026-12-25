import KiwiLean.R420.Center
import KiwiLean.R420.CenteredDual

/-! Full affine rank follows from centeredness and full angular rank,
and survives arbitrary sufficiently small angular perturbation. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Matrix Filter Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}

theorem centered_affine_rank (M : Fin d → V → ℝ)
    (center : Centered M) (rank : finrank ℝ (Submodule.span ℝ (Set.range M))=d) :
    finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 M))) = d+1 := by
  let H := Submodule.span ℝ (Set.range M)
  let L := ℝ ∙ (1 : V→ℝ)
  have no : (1 : V→ℝ) ∉ H := by
    intro h
    have e := center 1 h (fun _=>by norm_num)
    exact one_ne_zero (congrFun e (Classical.arbitrary V))
  have inf : L⊓H = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha.1
    by_cases hz : c=0
    · simp [hz]
    have h := H.smul_mem c⁻¹ ha.2
    rw [smul_smul,inv_mul_cancel₀ hz,one_smul] at h
    exact (no h).elim
  have ldim : finrank ℝ L=1 := finrank_span_singleton (by exact one_ne_zero)
  have e := Submodule.finrank_sup_add_finrank_inf_eq L H
  rw [inf,finrank_bot,add_zero,ldim,rank] at e
  rw [Section.affineRows,add_comm]
  exact e

theorem affine_rank_open (M : Fin d → V → ℝ)
    (center : Centered M) (rank : finrank ℝ (Submodule.span ℝ (Set.range M))=d) :
    ∀ᶠ N in 𝓝 M, Centered N ∧
      finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 N)))=d+1 := by
  filter_upwards [centered_rank_open M rank center] with N h
  exact ⟨h.2,centered_affine_rank N h.2 h.1⟩

#print axioms affine_rank_open
end KiwiLean.R420.Wall
