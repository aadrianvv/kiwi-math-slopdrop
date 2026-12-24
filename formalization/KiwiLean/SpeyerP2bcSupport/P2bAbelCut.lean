module

public import KiwiLean.SpeyerP2bcSupport.SignedCutChart
public import KiwiLean.SpeyerP2bcSupport.RayRegroup
public import KiwiLean.SpeyerP2bcSupport.P2bCutRegroup

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem weighted_prefix_gap_sum {n : ℕ} (a : Fin (n+1) → ℝ) (S : Finset (Fin (n+1))) :
    (S.card:ℝ) * a (Fin.last n) - ∑ j ∈ S, a j =
      ∑ i : Fin n, ((S.filter (fun j => j.val ≤ i.val)).card:ℝ) * (a i.succ-a i.castSucc) := by
  have H : (∑ _j ∈ S, a (Fin.last n)) = (S.card:ℝ) * a (Fin.last n) := by
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [←H,←Finset.sum_sub_distrib]
  simp_rw [sum_tail_gaps]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

noncomputable def cutPositions {n : ℕ} (s : FinOrder n) (I : Set (Fin n)) :
    Finset (Fin n) := Finset.univ.filter (fun j => s j ∈ I)

theorem cutPositions_card_aux {n : ℕ} (s : FinOrder n) (I : Set (Fin n)) (k : ℕ) :
    ((cutPositions s I).filter (fun j=>j.val<k)).card = (I∩orderPrefixSet s k).ncard := by
  let W := (cutPositions s I).filter (fun j=>j.val<k)
  have HI : s '' (W : Set (Fin n)) = I∩orderPrefixSet s k := by
    ext x
    obtain ⟨j,rfl⟩ := s.surjective x
    simp [W,cutPositions,orderPrefixSet,atPos]
  rw [←HI,ncard_image_of_injective _ s.injective,Set.ncard_coe_finset]

theorem cutPositions_card {n : ℕ} (s : FinOrder n) (I : Set (Fin n)) :
    (cutPositions s I).card = I.ncard := by
  have E : orderPrefixSet s n = univ := by
    ext i
    exact iff_of_true (s.symm i).isLt (mem_univ i)
  simpa only [Finset.filter_true_of_mem (fun j _ => (j:Fin n).isLt),E,inter_univ] using
    cutPositions_card_aux s I n

theorem cutPositions_greedy {n : ℕ} (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) :
    cutPositions s (greedyPrefixSet M s (n+2)) = orderA M s := by
  ext j
  simp [cutPositions,greedyPrefixSet,orderA,atPos]

theorem cutPositions_base_prefix_difference {n : ℕ}
    (M : Matroid (Fin (n+2))) (hg : M.E=univ) (s : FinOrder (n+2))
    (I : Set (Fin (n+2))) (hI : M.IsBase I) (z : Fin (n+2) → ℝ) :
    (∑ j ∈ cutPositions s I, z (s j)) - ∑ j ∈ orderA M s, z (s j) =
      ∑ i : Fin (n+1),
        ((zRank M (orderPrefixSet s (i.val+1))-zCard (I∩orderPrefixSet s (i.val+1)) : ℤ):ℝ) *
          (z (s i.succ)-z (s i.castSucc)) := by
  let B := greedyPrefixSet M s (n+2)
  have F := weighted_prefix_gap_sum (z ∘ s) (cutPositions s B)
  have E := weighted_prefix_gap_sum (z ∘ s) (cutPositions s I)
  simp only [Function.comp_apply] at F E
  have Hcard : (cutPositions s I).card = (cutPositions s B).card := by
    rw [cutPositions_card,cutPositions_card]
    exact mod_cast congrArg ENat.toNat (hI.encard_eq_eRank.trans (greedyFullBase M s hg).encard_eq_eRank.symm)
  rw [Hcard] at E
  rw [←cutPositions_greedy M s]
  calc
    _ = (((cutPositions s B).card:ℝ)*z (s (Fin.last (n+1))) - ∑ j∈cutPositions s B,z (s j)) -
        (((cutPositions s B).card:ℝ)*z (s (Fin.last (n+1))) - ∑ j∈cutPositions s I,z (s j)) := by ring
    _ = _ := by
      rw [F,E,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have vv (j : Fin (n+2)) : j.val ≤ i.val ↔ j.val < i.val+1 := by omega
      simp only [vv,cutPositions_card_aux]
      have hB := greedyFullBase_inter_prefix M s hg (i.val+1) (by have := i.isLt; omega)
      have hr := zRank_eq_zCard_of_basis hB
      change zRank M (orderPrefixSet s (i.val+1)) = zCard (B∩orderPrefixSet s (i.val+1)) at hr
      rw [hr]
      simp only [zCard,Set.ncard,Int.cast_sub,Int.cast_natCast,sub_mul]

#print axioms cutPositions_base_prefix_difference
end KiwiLean.Speyer.Structure.Cells
