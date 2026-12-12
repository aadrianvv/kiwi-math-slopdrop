module

public import KiwiLean.SpeyerP2bcSupport.P2bCutBasics
public import KiwiLean.SpeyerP2aFullSupport.SpeyerOrderQuadratic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

theorem prefix_cut_unique {n : ℕ} (s : FinOrder (n+2)) (i j : Fin (n+1))
    (h : orderPrefixSet s (i.val+1) = orderPrefixSet s (j.val+1)) : i = j := by
  apply Fin.ext
  have E (a : Fin (n+1)) : atPos s (s a.castSucc) = a.val := by simp [atPos]
  have hi : s i.castSucc ∈ orderPrefixSet s (j.val+1) := by
    rw [← h]
    change atPos s (s i.castSucc) < i.val+1
    rw [E]
    omega
  have hj : s j.castSucc ∈ orderPrefixSet s (i.val+1) := by
    rw [h]
    change atPos s (s j.castSucc) < j.val+1
    rw [E]
    omega
  change atPos s (s i.castSucc) < j.val+1 at hi
  change atPos s (s j.castSucc) < i.val+1 at hj
  rw [E] at hi hj
  omega

theorem orderPrefix_nonempty_proper {n : ℕ} (s : FinOrder (n+2)) (i : Fin (n+1)) :
    (orderPrefixSet s (i.val+1)).Nonempty ∧ orderPrefixSet s (i.val+1) ≠ univ := by
  constructor
  · refine ⟨s i.castSucc,?_⟩
    change atPos s (s i.castSucc) < i.val + 1
    simp [atPos]
  · intro h
    have H : s i.succ ∈ orderPrefixSet s (i.val+1) := by rw [h]; trivial
    change atPos s (s i.succ) < i.val+1 at H
    simp [atPos] at H

theorem refines_centeredCut_prefix {n : ℕ} (s : FinOrder (n+1)) (k : ℕ) :
    refinesPoint s (centeredCutPoint (orderPrefixSet s k)) := by
  intro i j hij
  have D := cut_scores_diff (orderPrefixSet s k) (s i) (s j)
  have E (a : Fin (n+1)) : s a ∈ orderPrefixSet s k ↔ a.val < k := by
    change atPos s (s a) < k ↔ a.val < k
    simp [atPos]
  simp only [E] at D
  change (centeredCutPoint (orderPrefixSet s k)).val (s j) ≤
    (centeredCutPoint (orderPrefixSet s k)).val (s i)
  by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi,hj] at D <;>
    first | linarith | exact False.elim (hi (lt_of_le_of_lt hij hj))

theorem cut_prefix_exists_of_refines {n : ℕ} (s : FinOrder (n+2)) (F : Set (Fin (n+2)))
    (hne : F.Nonempty) (hp : F ≠ univ) (hs : refinesPoint s (centeredCutPoint F)) :
    ∃ i : Fin (n+1), orderPrefixSet s (i.val+1) = F := by
  let S := (Finset.univ : Finset (Fin (n+2))).filter (fun j => s j ∈ F)
  have H (j : Fin (n+2)) : j ∈ S ↔ s j ∈ F := by simp [S]
  have hs0 : S.Nonempty := ⟨0,(H _).mpr (cut_first_mem F hne s hs)⟩
  let j := S.max' hs0
  have hj := (H j).mp (Finset.max'_mem S hs0)
  have hlt : j.val < n+1 := by
    apply lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
    intro eq
    have e : j = Fin.last (n+1) := Fin.ext eq
    exact cut_last_notMem F hp s hs (e ▸ hj)
  refine ⟨⟨j.val,hlt⟩,?_⟩
  ext a
  change (s.symm a).val < j.val+1 ↔ a ∈ F
  constructor
  · intro ha
    by_contra hb
    have hh := hs (show s.symm a ≤ j from Nat.le_of_lt_succ ha)
    change (centeredCutPoint F).val (s j) ≤ (centeredCutPoint F).val (s (s.symm a)) at hh
    rw [s.apply_symm_apply] at hh
    have D := cut_scores_diff F (s j) a
    rw [ite_eq_left hj,ite_eq_right hb] at D
    linarith
  · intro ha
    have hm : s.symm a ∈ S := (H _).mpr (by simpa using ha)
    exact Nat.lt_succ_of_le (Finset.le_max' S _ hm)

noncomputable def deletedEdgeDen {n : ℕ} (z : Fin (n+2) → ℝ) (s : FinOrder (n+2))
    (i : Fin (n+1)) : ℝ :=
  ∏ j ∈ (Finset.univ.erase i), (z (s j.succ)-z (s j.castSucc))

theorem orderD_eq_edge_times_deleted {n : ℕ} (z : Fin (n+2) → ℝ) (s : FinOrder (n+2))
    (i : Fin (n+1)) :
    orderD z s = (z (s i.succ)-z (s i.castSucc))*deletedEdgeDen z s i := by
  rw [orderD,deletedEdgeDen,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

theorem tiedDen_centeredCut_prefix {n : ℕ} (s : FinOrder (n+2)) (i : Fin (n+1))
    (z : Fin (n+2) → ℝ) :
    tiedDen s (centeredCutPoint (orderPrefixSet s (i.val+1))) z = deletedEdgeDen z s i := by
  let F := orderPrefixSet s (i.val+1)
  have EF (a : Fin (n+2)) : s a ∈ F ↔ a.val < i.val+1 := by
    change atPos s (s a) < i.val+1 ↔ _
    simp [atPos]
  have E (j : Fin (n+1)) :
      j ∈ tiedIndices (orderRow s) (centeredCutPoint F) ↔ j ≠ i := by
    simp only [tiedIndices,Finset.mem_filter,Finset.mem_univ,true_and]
    change (centeredCutPoint F).val (s j.castSucc) -
      (centeredCutPoint F).val (s j.succ) = 0 ↔ j ≠ i
    rw [cut_scores_diff]
    simp only [EF,Fin.val_castSucc,Fin.val_succ]
    by_cases h : j.val = i.val
    · have he : j = i := Fin.ext h
      simp [he]
    · have hn : j ≠ i := fun e => h (congrArg Fin.val e)
      rw [iff_true_intro hn]
      by_cases hl : j.val < i.val
      · simp [show j.val < i.val+1 by omega,show j.val+1 < i.val+1 by omega]
      · simp [show ¬j.val < i.val+1 by omega, show ¬j.val+1 < i.val+1 by omega]
  unfold tiedDen deletedEdgeDen
  symm
  exact Finset.prod_subtype (Finset.univ.erase i) (fun j => by simpa only [Finset.mem_erase,Finset.mem_univ,and_true] using (E j).symm)
    (fun j => z (s j.succ)-z (s j.castSucc))

#print axioms tiedDen_centeredCut_prefix
#print axioms cut_prefix_exists_of_refines
#print axioms refines_centeredCut_prefix
end KiwiLean.Speyer.Structure.Cells
