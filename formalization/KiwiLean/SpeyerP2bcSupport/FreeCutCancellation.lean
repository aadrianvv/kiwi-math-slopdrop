module

public import KiwiLean.SpeyerP2bcSupport.FreeCorrectedSum

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure Matroid Polynomial
open scoped BigOperators Classical Polynomial

theorem free_pivot_correction_order {n : ℕ} (M : Matroid (Fin (n+2))) (s : FinOrder (n+2))
    (b : Fin (n+2)) (H : ∀ k, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ b.val)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (W : ℝ) :
    W / orderD z s * (z (s (Fin.last (n+1)))-z (s b)) =
      ∑ i : Fin (n+1), W / deletedEdgeDen z s i *
        (if M.eRk (orderPrefixSet s (i.val+1))=M.eRank then (1:ℝ) else 0) := by
  have E := sum_tail_gaps (z ∘ s) b
  simp only [Function.comp_apply] at E
  rw [E,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ei := prefix_spans_iff_after_pivot M s b H i
  by_cases h : b.val ≤ i.val
  · rw [ite_eq_left h,ite_eq_left (ei.mpr h),orderD_eq_edge_times_deleted z s i]
    have hd : z (s i.succ)-z (s i.castSucc) ≠ 0 :=
      sub_ne_zero.mpr (fun he => Fin.castSucc_lt_succ.ne ((s.injective (hz he)).symm))
    simp only [mul_one]
    rw [div_mul_eq_div_div_swap,div_mul_cancel₀ _ hd]
  · simp [h,mt ei.mp h]

theorem localQuotientPoly_free_top_eq_unfiltered {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=Set.univ)
    (hr : 1 ≤ M.eRank.toNat) (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    (localQuotientPoly (addFreePoint M) z true).coeff (M.eRank.toNat-1) =
      (localQuotientPoly M (fun i => z i.castSucc) false).coeff (M.eRank.toNat-1) := by
  let a (i : Fin (n+1)) := z i.castSucc
  have ha : Function.Injective a := hz.comp (Fin.castSucc_injective (n+1))
  choose b hb H using fun s : FinOrder (n+1) => prefix_rank_completion_pivot M hM s (by omega)
  have he := localQuotientPoly_free_difference M hM b hb H z hz
  dsimp only at he
  by_cases hR : M.eRank.toNat=1
  · have K := congrArg (fun P : ℝ[X] => P.coeff 0) he
    simpa [hR,coeff_sub,sub_eq_zero] using K
  · cases n with
    | zero =>
      have Hs := eRank_nat_le_size M hM
      omega
    | succ n =>
      let d := M.eRank.toNat-2
      have Hd : d+1 = M.eRank.toNat-1 := by dsimp [d]; omega
      have He := congrArg (fun P : ℝ[X] => P.coeff (d+1)) he
      simp only [coeff_sub,coeff_mul_X,finsetSum_coeff,coeff_C_mul] at He
      rw [←Hd,←sub_eq_zero,He]
      have E :
          (∑ s,
            (adjacentDenom (List.ofFn fun j => z (s j).castSucc))⁻¹ *
                ((z (s (Fin.last (n + 1))).castSucc - z (s (b s)).castSucc) *
                  (filteredQuotientNumerator M s a).coeff d)) =
          ∑ s, ∑ i : Fin (n+1),
            ((filteredQuotientNumerator M s a).coeff d / deletedEdgeDen a s i) *
              (if M.eRk (orderPrefixSet s (i.val+1))=M.eRank then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        have hd : adjacentDenom (List.ofFn fun j => z (s j).castSucc) = orderD a s := by
          rw [adjacentDenom_ofFn]
          rfl
        rw [hd,←free_pivot_correction_order M s (b s) (H s) a ha]
        change _ = _ / _ * (z (s (Fin.last (n+1))).castSucc-z (s (b s)).castSucc)
        rw [div_eq_mul_inv]
        ring
      simp only [Function.comp_def]
      rw [E]
      exact filtered_spanning_cut_total_zero M hM a ha d (by dsimp [d]; omega)

#print axioms localQuotientPoly_free_top_eq_unfiltered
end KiwiLean.Speyer.Structure.Cells
