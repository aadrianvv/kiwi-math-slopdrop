module

public import KiwiLean.SpeyerP2bcSupport.P2bTerminalActual
public import KiwiLean.SpeyerP2bcSupport.FreeCutCancellation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure Matroid Polynomial Set
open scoped BigOperators Classical Polynomial

theorem local_prefix_top_free_actual {n : ℕ} (M : Matroid (Fin (n+1))) (hG : M.E=univ)
    (hN : ∀ i, M.IsNonloop i) (hr : 1 ≤ M.eRank.toNat) (z : Fin (n+1) → ℝ)
    (hz : Function.Injective z) :
    (localQuotientPoly M z false).coeff (M.eRank.toNat-1) =
      (-1:ℝ)^(1+M.eRank.toNat) * (actualG (addFreePoint M)).coeff M.eRank.toNat := by
  obtain ⟨w,hw⟩ := Set.infinite_univ.exists_notMem_finset (Finset.univ.image z)
  let a : Fin (n+2) → ℝ := Fin.snoc z w
  have E (i : Fin (n+1)) : a i.castSucc = z i := by simp [a]
  have ha : Function.Injective a := by
    intro i j h
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · rename_i j
      exfalso
      apply hw.2
      have hh : w = z j := by simpa [a] using h
      rw [hh]
      exact Finset.mem_image_of_mem z (Finset.mem_univ _)
    · rename_i i
      exfalso
      apply hw.2
      have hh : z i = w := by simpa [a] using h
      rw [←hh]
      exact Finset.mem_image_of_mem z (Finset.mem_univ _)
    · simp only [Fin.castSucc_inj]
      exact hz (by simpa only [E] using h)
  let N := addFreePoint M
  have hg : N.E=univ := addFreePoint_ground M hG
  have hC : CircuitConnected N := addFreePoint_connected hG hN
  have hR : N.eRank=M.eRank := addFreePoint_rank_eq M hG
  have hne : N.E.Nonempty := by rw [hg]; exact univ_nonempty
  have hcard : 1<N.E.ncard := by simp [hg]
  have hnocol (i : Fin (n+2)) : ¬N.IsColoop i :=
    (connected_nonloop_and_noncoloop N hC hcard (by simp [hg])).2
  have HQ := localQuotientPoly_free_top_eq_unfiltered M hG hr a ha
  have HT := local_terminal_top_actual N hg hnocol (by rwa [hR]) a ha
  rw [hR,connected_component_count_one N hC hne] at HT
  change (localQuotientPoly N a true).coeff (M.eRank.toNat-1) = _ at HQ
  rw [show (fun i => a i.castSucc) = z from funext E] at HQ
  exact HQ.symm.trans HT

#print axioms local_prefix_top_free_actual
end KiwiLean.Speyer.Structure.Cells
