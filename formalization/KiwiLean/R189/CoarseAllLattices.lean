import KiwiLean.R189.ActualSeysenEndpoint
import KiwiLean.R189.StableFiltration

/-!
# The original Seysen proof: all actual lattices, coarse window

This joins the stable-factor recursion to the actual integer basis
change and reciprocal basis. It is separate from the sharper
small-peels exponent in the ranked entry.
-/

namespace KiwiLean.R189.CoarseAllLattices

open Module StableFiltration MatchedBasisGramSchmidt MatchedUniformEndpoints
open GramSchmidtCoordinates LatticeGaussianPoisson ActualSeysenEndpoint

noncomputable section

theorem exists_basis_with_coarse_uniform_window (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    let n := finrank ℝ E
    ∃ b : Basis (Fin n) ℤ L, ∀ i, ‖(b i:E)‖ * ‖dualAmbientBasis b i‖ ≤
      (4 * (n:ℝ) * ((n:ℝ)+1)^10) * (uniformHi n / uniformLo n) := by
  intro n
  obtain ⟨k,b,pos,ratios⟩ := exists_basis_ordered_gs_ratio E L n le_rfl
  have kEq : k = n := by
    change k = finrank ℝ E
    rw [← ZLattice.rank ℝ L, Module.finrank_eq_card_basis b, Fintype.card_fin]
  subst k
  have len (i : Fin n) : length (b.ofZLatticeBasis ℝ) i = gsLength b i := by
    unfold length gsLength
    congr 1
    congr 1
    funext j
    exact b.ofZLatticeBasis_apply ℝ L j
  obtain ⟨loPos,hiPos⟩ := coarse_window_pos n
  apply exists_actual_sheared_basis b (div_nonneg hiPos.le loPos.le)
  intro a c ordering
  rw [len, len]
  exact (div_le_iff₀ (pos c)).2 (ratios a c ordering)

end

end KiwiLean.R189.CoarseAllLattices
