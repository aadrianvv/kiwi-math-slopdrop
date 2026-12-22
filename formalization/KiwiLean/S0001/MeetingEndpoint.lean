import KiwiLean.S0001.MeetingAssembly
import KiwiLean.S0001.CutHeatSetup

open scoped BigOperators Matrix
open Finset KiwiLean.S0001.Cut
namespace KiwiLean.S0001

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two maximal times for additive reversibilization and the independent
    pair chain are attained. This isolates only the general stationary
    collision principle; both time parameters refer to actual finite-state
    generator solutions, not assumed numerical bounds. -/
theorem setup_exact_maxima_of_stationary_principle {Q : V → V → ℝ}
    (S : AldousSetup Q) (hPrinciple : StationaryKilledCollision (V×V)) :
    ∃ Hs M : ℝ, (0 < Hs) ∧
      (∃ x y, Hs = S.hs y x) ∧ (∀ y x, S.hs y x ≤ Hs) ∧
      (∃ x : V×V, M = S.m x) ∧ (∀ x, S.m x ≤ M) ∧
      M ≤ 20 * Hs ∧ Hs ≤ 2 * ((Fintype.card V : ℝ)-1) * S.H ∧
      M ≤ 40 * ((Fintype.card V : ℝ)-1) * S.H := by
  obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp S.n_large
  obtain ⟨⟨u,v⟩, _, hmax⟩ := Finset.exists_max_image (univ : Finset (V×V))
    (fun p ↦ S.hs p.1 p.2) ⟨(x,y),mem_univ _⟩
  let Hs := S.hs u v
  have hHs : ∀ y x, S.hs y x ≤ Hs := fun y x ↦ hmax (y,x) (mem_univ _)
  have hpositive : 0 < S.hs y x := by
    by_contra! hnp
    have hz : S.hs y x = 0 := le_antisymm hnp (S.hs_nonneg y x)
    have he := (S.hs_weighted_dir y).2 x hxy
    have hle : (∑ z, S.c x z * (S.hs y x - S.hs y z)) ≤ 0 := by
      exact Finset.sum_nonpos fun z _ ↦ mul_nonpos_of_nonneg_of_nonpos (S.c_nonneg x z)
        (sub_nonpos.mpr (by rw [hz]; exact S.hs_nonneg y z))
    rw [he] at hle
    linarith [S.w_pos x]
  have hHspos := hpositive.trans_le (hHs y x)
  have hmb := pair_mean_bound_of_stationary_principle S.w S.a S.hs S.m Hs
    S.w_pos S.w_sum S.a_nonneg S.a_balanced hHspos S.hs_nonneg hHs S.hs_weighted_dir S.m_dir hPrinciple
  obtain ⟨z, _, hmmax⟩ := Finset.exists_max_image (univ : Finset (V×V)) S.m ⟨(x,y),mem_univ _⟩
  have hb : Hs ≤ 2 * ((Fintype.card V : ℝ)-1) * S.H := by
    have hs := S.Hs_upper u v
    dsimp [Hs]
    linarith
  refine ⟨Hs,S.m z,hHspos,⟨v,u,rfl⟩,hHs,⟨z,rfl⟩,fun p ↦ hmmax p (mem_univ _),hmb z,hb,?_⟩
  linarith [hmb z,hb]

end KiwiLean.S0001

#print axioms KiwiLean.S0001.setup_exact_maxima_of_stationary_principle
