import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import KiwiLean.P9a.LatticeHelly

/-! Every nonempty integral level of a nonzero integer linear form carries an
affine copy of the full lower-dimensional lattice. Primitivity is not needed. -/
namespace KiwiLean.P9a
open Set Wave2_6
noncomputable section

abbrev ZVec (d : ℕ) := Fin d → ℤ
abbrev RVec (d : ℕ) := Fin d → ℝ

variable {d m : ℕ}

private theorem extend_matrix (g : ZVec d →ₗ[ℤ] ZVec m) :
    ∃ G : RVec d →ₗ[ℝ] RVec m, ∀ x, G (standardLattice x) = standardLattice (g x) := by
  let M := LinearMap.toMatrix' g
  refine ⟨(M.map (fun x ↦ (x : ℝ))).mulVecLin, ?_⟩
  intro x
  rw [← LinearMap.toMatrix'_mulVec g x]
  funext i
  simp [M, Matrix.mulVec, dotProduct, standardLattice]

theorem rank_kernel {f : ZVec (d+1) →ₗ[ℤ] ℤ} (hf : f ≠ 0) :
    Module.finrank ℤ (LinearMap.ker f) = d := by
  have hn : Nontrivial (LinearMap.range f) :=
    Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hf)
  have hp : 0 < Module.finrank ℤ (LinearMap.range f) := Module.finrank_pos_iff.mpr hn
  have hl := (LinearMap.range f).finrank_le
  rw [Module.finrank_self] at hl
  have he := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, Module.finrank_pi, Fintype.card_fin] at he
  omega

/-- The extension is required to be injective only on lattice points. This
suffices to pull back finite traces and to compare their extreme-point counts. -/
theorem slice_chart {f : ZVec (d+1) →ₗ[ℤ] ℤ} (hf : f ≠ 0) (a : ZVec (d+1)) :
    ∃ (ι : ZVec d → ZVec (d+1)) (φ : RVec d →ᵃ[ℝ] RVec (d+1)),
      Function.Injective ι ∧ (∀ x, φ (standardLattice x) = standardLattice (ι x)) ∧
      ∀ y, y ∈ range ι ↔ f y = f a := by
  let e := (Module.finBasisOfFinrankEq ℤ (LinearMap.ker f) (rank_kernel hf)).equivFun
  let g : ZVec d →ₗ[ℤ] ZVec (d+1) := (LinearMap.ker f).subtype.comp e.symm.toLinearMap
  obtain ⟨G, hG⟩ := extend_matrix g
  let φ := (AffineEquiv.constVAdd ℝ _ (standardLattice a)).toAffineMap.comp G.toAffineMap
  refine ⟨fun x ↦ a + g x, φ, ?_, ?_, ?_⟩
  · intro x y he
    have hh : g x = g y := add_left_cancel he
    exact e.symm.injective (Subtype.ext hh)
  · intro x
    change standardLattice a + G (standardLattice x) = standardLattice (a + g x)
    rw [hG]
    funext i
    exact (Int.cast_add (a i) (g x i)).symm
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    have hx : f (g x) = 0 := (e.symm x).2
    rw [map_add, hx, add_zero]
  intro hy
  have hm : y - a ∈ LinearMap.ker f := by rw [LinearMap.mem_ker, map_sub, hy, sub_self]
  let z : LinearMap.ker f := ⟨y - a, hm⟩
  refine ⟨e z, ?_⟩
  change a + (e.symm (e z)).val = y
  rw [e.symm_apply_apply]
  change a + (y - a) = y
  abel

#print axioms slice_chart
end
end KiwiLean.P9a
