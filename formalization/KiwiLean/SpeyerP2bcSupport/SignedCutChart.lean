module

public import KiwiLean.SpeyerP2bcSupport.P2bCutProduct
public import KiwiLean.SpeyerP2bcSupport.LocalPrefixActual

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Penultimate Matroid Polynomial Set
open scoped BigOperators Classical Polynomial

theorem centeredCut_last_chart_positive_rank_of_flat {n : ℕ}
    (M : Matroid (Fin (n+1))) (hG : M.E=univ) (F : Set (Fin (n+1))) (_hne : F.Nonempty)
    (hp : F≠univ) (hF : M.IsFlat F) (s : FinOrder (n+1))
    (hs : refinesPoint s (centeredCutPoint F)) :
    let x := centeredCutPoint F
    1 ≤ (canonicalBlock M s x hs (levelAt s x (Fin.last n))).eRank.toNat := by
  dsimp only
  let x := centeredCutPoint F
  let b := levelAt s x (Fin.last n)
  let f := blockEnumeration s s x hs b
  let T := canonicalBlock M s x hs b
  have hg (i : Fin (fiberSpan s x b+1)) : i ∈ T.E := by
    change i ∈ (canonicalBlock M s x hs b).E
    rw [canonicalBlock_ground]
    trivial
  have ne0 : T.IsNonloop 0 := by
    have H := blockEnumeration_range M s s x hs hs b
    change Set.range f = (blockMatroid M x (x.val (s (Fin.last n)))).E at H
    rw [blockMatroid_last_cut M hG F hp s hs] at H
    have hm : f 0 ∈ (M ／ F).E := H ▸ mem_range_self 0
    change ((blockMatroid M x (x.val (s (Fin.last n)))).comap f).IsNonloop 0
    rw [blockMatroid_last_cut M hG F hp s hs,chart_nonloop,←not_isLoop_iff hm,
      contract_isLoop_iff_mem_closure,hF.closure]
    tauto
  have h := T.eRk_le_eRank ({0} : Set (Fin (fiberSpan s x b+1)))
  rw [ne0.eRk_eq] at h
  exact ENat.toNat_le_toNat h (by rw [←eRk_ground]; exact finite_eRk _ _)

theorem cutQWeight_signed_top_chart {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E=univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i) (hr : 2 ≤ M.eRank.toNat)
    (F : Set (Fin (n+2))) (hne : F.Nonempty) (hp : F ≠ univ) (hF : M.IsFlat F)
    (s : FinOrder (n+2)) (hs : refinesPoint s (centeredCutPoint F))
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    let x := centeredCutPoint F
    let N := canonicalBlock M s x hs (levelAt s x 0)
    let T := canonicalBlock M s x hs (levelAt s x (Fin.last (n+1)))
    (-1:ℝ)^M.eRank.toNat * cutQWeight M F z =
      (-1:ℝ)^(1+circuitComponentCount T) *
        (actualG (addFreePoint N)).coeff N.eRank.toNat * (actualG T).coeff T.eRank.toNat := by
  dsimp only
  let x := centeredCutPoint F
  let a := levelAt s x 0
  let b := levelAt s x (Fin.last (n+1))
  let N := canonicalBlock M s x hs a
  let T := canonicalBlock M s x hs b
  let za := localBlockLabels s s x hs z a
  let zb := localBlockLabels s s x hs z b
  have hR : N.eRank.toNat+T.eRank.toNat = M.eRank.toNat := by
    have H := block_ranks_total M hG s x hs
    rw [sum_levels_centeredCut F hne hp s hs] at H
    exact H
  have HN : 1 ≤ N.eRank.toNat := centeredCut_first_chart_positive_rank M hN F hne s hs
  have HT : 1 ≤ T.eRank.toNat := centeredCut_last_chart_positive_rank_of_flat M hG F hne hp hF s hs
  have hA := local_prefix_top_free_actual N (canonicalBlock_ground M s x hs a)
    (centeredCut_first_chart_nonloops M hN F hne s hs) HN za
    (hz.comp (blockEnumeration_injective s s x hs a))
  have hB := local_terminal_top_actual T (canonicalBlock_ground M s x hs b)
    (centeredCut_last_chart_no_coloops M hG hC F hp s hs) HT zb
    (hz.comp (blockEnumeration_injective s s x hs b))
  have HC := cutQWeight_exact_product M hG hN hC hr F hne hp s hs z hz
  change cutQWeight M F z = if T.eRank.toNat=0 then 0 else
    (localQuotientPoly N za false).coeff (N.eRank.toNat-1) *
      (localQuotientPoly T zb true).coeff (T.eRank.toNat-1) at HC
  rw [ite_eq_right (by omega : T.eRank.toNat ≠ 0),hA,hB] at HC
  rw [HC]
  change _ = (-1:ℝ)^(1+circuitComponentCount T) * _ * _
  have E : (-1:ℝ)^M.eRank.toNat * (-1:ℝ)^(1+N.eRank.toNat) *
      (-1:ℝ)^(circuitComponentCount T+T.eRank.toNat) = (-1:ℝ)^(1+circuitComponentCount T) := by
    rw [←pow_add,←pow_add,
      show M.eRank.toNat+(1+N.eRank.toNat)+(circuitComponentCount T+T.eRank.toNat) =
        2*M.eRank.toNat+(1+circuitComponentCount T) by omega,pow_add,pow_mul]
    norm_num
  linear_combination E * (actualG (addFreePoint N)).coeff N.eRank.toNat * (actualG T).coeff T.eRank.toNat

#print axioms cutQWeight_signed_top_chart
end KiwiLean.Speyer.Structure.Cells
