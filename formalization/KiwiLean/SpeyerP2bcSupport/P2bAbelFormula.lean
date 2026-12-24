module

public import KiwiLean.SpeyerP2bcSupport.P2bAbelCut

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem actualG_penultimate_with_cut_weights {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hm : CircuitConnected M) (hc : ∀ i, ¬M.IsColoop i) (hr : 2 ≤ M.eRank.toNat)
    (I : Set (Fin (n+2))) (hI : M.IsBase I) (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    (actualG M).coeff (M.eRank.toNat-1) =
      (-1:ℝ)^M.eRank.toNat *
        ∑ F : Set (Fin (n+2)), if F.Nonempty ∧ F ≠ univ then
          cutQWeight M F z * ((zRank M F-zCard (I∩F) : ℤ):ℝ)
        else 0 := by
  let W (s : FinOrder (n+2)) := penultimateQWeight M s z
  let D (F : Set (Fin (n+2))) : ℝ := ((zRank M F-zCard (I∩F):ℤ):ℝ)
  let c : ℝ := ∑ j : Fin (n+2), if j∈I then z j else 0
  have H := actualG_coeff_positive_degree_connected M hm id Function.injective_id
    (by simpa using hg.symm) (i:=M.eRank.toNat-1) (by omega) (by omega) z hz
  rw [Matroid.comap_id,show 1+(M.eRank.toNat-1)=M.eRank.toNat by omega] at H
  have h0 := penultimate_full_chamber_Q_zero M hg hc hr z hz
  change (∑ s, W s/orderD z s) = 0 at h0
  have hc' (s : FinOrder (n+2)) : (∑ j∈cutPositions s I,z (s j))=c := by
    simp only [cutPositions,Finset.sum_filter,c]
    exact Equiv.sum_comp s (fun j => if j∈I then z j else 0)
  rw [H]
  congr 1
  calc
    _ = ∑ s, W s / orderD z s * (-(∑ j∈orderA M s,z (s j))) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [orderDegreeWeight,orderA_card M hg s,
        show M.eRank.toNat-(M.eRank.toNat-1)=1 by omega,prod_one_CX_coeff_one,
        show M.eRank.toNat-1-1=M.eRank.toNat-2 by omega]
      dsimp only [W,penultimateQWeight]
      simp only [Finset.sum_neg_distrib]
      ring
    _ = ∑ s, W s / orderD z s * (c-∑ j∈orderA M s,z (s j)) := by
      simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,h0,zero_mul,zero_sub,
        mul_neg,Finset.sum_neg_distrib]
    _ = ∑ s, ∑ i : Fin (n+1), (W s / deletedEdgeDen z s i) * D (orderPrefixSet s (i.val+1)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← hc' s,cutPositions_base_prefix_difference M hg s I hI z,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hd : z (s i.succ)-z (s i.castSucc) ≠ 0 :=
        sub_ne_zero.mpr (fun he => Fin.castSucc_lt_succ.ne ((s.injective (hz he)).symm))
      rw [orderD_eq_edge_times_deleted z s i]
      change _ * (D _ * _) = _
      rw [mul_comm (D _) _,←mul_assoc,div_mul_eq_div_div_swap,div_mul_cancel₀ _ hd]
    _ = _ := regroup_generic_deleted_edge_weights W D z

#print axioms actualG_penultimate_with_cut_weights
end KiwiLean.Speyer.Structure.Cells
