module

public import KiwiLean.SpeyerP2bcSupport.P2bTerminalClean
public import KiwiLean.SpeyerP2bcSupport.P2bQuotientScalar

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem local_terminal_top_actual {n : ℕ} (M : Matroid (Fin (n+1))) (hg : M.E=univ)
    (hc : ∀ i, ¬M.IsColoop i) (hr : 1 ≤ M.eRank.toNat)
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z) :
    (localQuotientPoly M z true).coeff (M.eRank.toNat-1) =
      (-1:ℝ)^(circuitComponentCount M+M.eRank.toNat)*(actualG M).coeff M.eRank.toNat := by
  cases n with
  | zero =>
    exfalso
    apply hc 0
    rw [isColoop_iff_forall_mem_isBase]
    intro B hB
    by_contra hb
    have H : B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have e : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
      exact hb (e ▸ hi)
    have E := hB.encard_eq_eRank
    rw [H,encard_empty] at E
    rw [←E,ENat.toNat_zero] at hr
    omega
  | succ n =>
    by_cases h : cleanGround M
    · exact local_terminal_top_actual_clean M hg h hr z hz
    · obtain ⟨e,he⟩ : ∃ e, M.IsLoop e := by
        by_contra! hL
        apply h
        intro i hi
        exact ⟨(not_isLoop_iff hi).mp (hL i),hc i⟩
      have hne : M.E ≠ ∅ := by rw [hg]; exact univ_nonempty.ne_empty
      rw [actualG,ite_eq_right hne,ite_eq_right h,coeff_zero,mul_zero,
        localQuotientPoly,finsetSum_coeff]
      have H := terminal_chamber_quotient_zero_of_loop M hg hc e he z hz (M.eRank.toNat-1) (by omega)
      refine (Finset.sum_congr rfl fun s _ => ?_).trans H
      rw [coeff_C_mul,adjacentDenom_ofFn,div_eq_mul_inv,mul_comm]
      rfl

#print axioms local_terminal_top_actual
end KiwiLean.Speyer.Structure.Cells
