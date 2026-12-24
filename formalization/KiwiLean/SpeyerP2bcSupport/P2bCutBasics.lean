module

public import KiwiLean.SpeyerP2bcSupport.P2bRawBraidCenter
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockOrders

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

noncomputable def centeredCutPoint {n : ℕ} (F : Set (Fin (n+1))) : RealZeroSum n :=
  centerScores (fun i=>if i∈F then 1 else 0)

theorem cut_scores_diff {n : ℕ} (F : Set (Fin (n+1))) (i j : Fin (n+1)) :
    (centeredCutPoint F).val i-(centeredCutPoint F).val j =
      (if i∈F then (1:ℝ) else 0)-(if j∈F then 1 else 0) :=
  centerScores_diff _ i j

theorem exists_order_refines_centeredCut {n : ℕ} (F : Set (Fin (n+1))) :
    ∃ s : FinOrder (n+1),refinesPoint s (centeredCutPoint F) :=
  exists_refining_order _

theorem cut_first_mem {n : ℕ} (F : Set (Fin (n+1))) (hne : F.Nonempty)
    (s : FinOrder (n+1)) (hs : refinesPoint s (centeredCutPoint F)) : s 0∈F := by
  obtain ⟨i,hi⟩ := hne
  have K := hs (Fin.zero_le (s.symm i))
  change (centeredCutPoint F).val (s (s.symm i)) ≤ (centeredCutPoint F).val (s 0) at K
  rw [s.apply_symm_apply] at K
  by_contra H
  have D := cut_scores_diff F i (s 0)
  rw [ite_eq_left hi,ite_eq_right H] at D
  linarith

theorem cut_last_notMem {n : ℕ} (F : Set (Fin (n+1))) (hp : F≠univ)
    (s : FinOrder (n+1)) (hs : refinesPoint s (centeredCutPoint F)) : s (Fin.last n)∉F := by
  obtain ⟨i,hi⟩ : ∃ i, i ∉ F := by
    by_contra! h
    exact hp (eq_univ_of_forall h)
  have K := hs (Fin.le_last (s.symm i))
  change (centeredCutPoint F).val (s (Fin.last n)) ≤ (centeredCutPoint F).val (s (s.symm i)) at K
  rw [s.apply_symm_apply] at K
  intro H
  have D := cut_scores_diff F (s (Fin.last n)) i
  rw [ite_eq_left H,ite_eq_right hi] at D
  linarith

theorem blockMatroid_first_cut {n : ℕ} (M : Matroid (Fin (n+1))) (F : Set (Fin (n+1)))
    (hne : F.Nonempty) (s : FinOrder (n+1)) (hs : refinesPoint s (centeredCutPoint F)) :
    blockMatroid M (centeredCutPoint F) ((centeredCutPoint F).val (s 0))=M ↾ F := by
  have h := cut_first_mem F hne s hs
  have L : {i | (centeredCutPoint F).val (s 0) < (centeredCutPoint F).val i} = (∅ : Set (Fin (n+1))) := by
    ext i
    have D := cut_scores_diff F i (s 0)
    rw [ite_eq_left h] at D
    simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
    intro Hlt
    by_cases H : i∈F <;> simp [H] at D <;> linarith
  have E : {i | (centeredCutPoint F).val i=(centeredCutPoint F).val (s 0)} = F := by
    ext i
    have D := cut_scores_diff F i (s 0)
    rw [ite_eq_left h] at D
    simp only [Set.mem_ofPred_eq]
    by_cases H : i∈F <;> simp [H] at D ⊢ <;> linarith
  rw [blockMatroid,L,E,contract_empty]

theorem blockMatroid_last_cut {n : ℕ} (M : Matroid (Fin (n+1))) (hg : M.E=univ)
    (F : Set (Fin (n+1))) (hp : F≠univ) (s : FinOrder (n+1))
    (hs : refinesPoint s (centeredCutPoint F)) :
    blockMatroid M (centeredCutPoint F) ((centeredCutPoint F).val (s (Fin.last n)))=M ／ F := by
  have h := cut_last_notMem F hp s hs
  have L : {i | (centeredCutPoint F).val (s (Fin.last n)) < (centeredCutPoint F).val i} = F := by
    ext i
    have D := cut_scores_diff F i (s (Fin.last n))
    rw [ite_eq_right h] at D
    simp only [Set.mem_ofPred_eq]
    by_cases H : i∈F <;> simp [H] at D ⊢ <;> linarith
  have E : {i | (centeredCutPoint F).val i=(centeredCutPoint F).val (s (Fin.last n))} =
      (M ／ F).E := by
    rw [contract_ground,hg]
    ext i
    have D := cut_scores_diff F i (s (Fin.last n))
    rw [ite_eq_right h] at D
    simp only [Set.mem_ofPred_eq,Set.mem_sdiff,Set.mem_univ,true_and]
    by_cases H : i∈F <;> simp [H] at D ⊢ <;> linarith
  rw [blockMatroid,L,E,restrict_ground_eq_self]

theorem centeredCut_level_cases {n : ℕ} (F : Set (Fin (n+1)))
    (hne : F.Nonempty) (hp : F ≠ univ) (s : FinOrder (n+1))
    (hs : refinesPoint s (centeredCutPoint F)) :
    let x := centeredCutPoint F
    ∀ k : levelsOf s x, k = levelAt s x 0 ∨ k = levelAt s x (Fin.last n) := by
  intro x k
  obtain ⟨i,hi⟩ := k.property
  by_cases H : s i ∈ F
  · left
    apply Subtype.ext
    change x.val (s i) = k.val at hi
    rw [← hi]
    have D := cut_scores_diff F (s i) (s 0)
    rw [ite_eq_left H,ite_eq_left (cut_first_mem F hne s hs)] at D
    change x.val (s i) = x.val (s 0)
    linarith
  · right
    apply Subtype.ext
    change x.val (s i) = k.val at hi
    rw [← hi]
    have D := cut_scores_diff F (s i) (s (Fin.last n))
    rw [ite_eq_right H,ite_eq_right (cut_last_notMem F hp s hs)] at D
    change x.val (s i) = x.val (s (Fin.last n))
    linarith

theorem centeredCut_level_ne {n : ℕ} (F : Set (Fin (n+1)))
    (hne : F.Nonempty) (hp : F ≠ univ) (s : FinOrder (n+1))
    (hs : refinesPoint s (centeredCutPoint F)) :
    let x := centeredCutPoint F
    levelAt s x 0 ≠ levelAt s x (Fin.last n) := by
  intro x eq
  have E := congrArg Subtype.val eq
  change x.val (s 0) = x.val (s (Fin.last n)) at E
  have D := cut_scores_diff F (s 0) (s (Fin.last n))
  rw [ite_eq_left (cut_first_mem F hne s hs),ite_eq_right (cut_last_notMem F hp s hs)] at D
  change x.val (s 0) - x.val (s (Fin.last n)) = 1 - 0 at D
  linarith

theorem sum_levels_centeredCut {n : ℕ} (F : Set (Fin (n+1)))
    (hne : F.Nonempty) (hp : F ≠ univ) (s : FinOrder (n+1))
    (hs : refinesPoint s (centeredCutPoint F)) {R : Type*} [AddCommMonoid R] :
    let x := centeredCutPoint F
    ∀ [Fintype (levelsOf s x)] (g : levelsOf s x → R),
       ∑ k, g k = g (levelAt s x 0) + g (levelAt s x (Fin.last n)) := by
  intro x inst g
  have U : (Finset.univ : Finset (levelsOf s x)) =
      {levelAt s x 0, levelAt s x (Fin.last n)} := by
    ext k
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact centeredCut_level_cases F hne hp s hs k
  rw [U,Finset.sum_pair (centeredCut_level_ne F hne hp s hs)]

theorem prod_levels_centeredCut {n : ℕ} (F : Set (Fin (n+1)))
    (hne : F.Nonempty) (hp : F ≠ univ) (s : FinOrder (n+1))
    (hs : refinesPoint s (centeredCutPoint F)) {R : Type*} [CommMonoid R] :
    let x := centeredCutPoint F
    ∀ [Fintype (levelsOf s x)] (g : levelsOf s x → R),
       ∏ k, g k = g (levelAt s x 0) * g (levelAt s x (Fin.last n)) :=
  sum_levels_centeredCut F hne hp s hs (R := Additive R)

theorem levels_centeredCut_two {n : ℕ} (F : Set (Fin (n+1)))
    (hne : F.Nonempty) (hp : F ≠ univ) (s : FinOrder (n+1))
    (hs : refinesPoint s (centeredCutPoint F)) :
    let x := centeredCutPoint F
    levelAt s x 0 ≠ levelAt s x (Fin.last n) ∧
      ∀ k : levelsOf s x, k = levelAt s x 0 ∨ k = levelAt s x (Fin.last n) :=
  ⟨centeredCut_level_ne F hne hp s hs,centeredCut_level_cases F hne hp s hs⟩

#print axioms prod_levels_centeredCut
#print axioms sum_levels_centeredCut
#print axioms blockMatroid_first_cut
#print axioms blockMatroid_last_cut
end KiwiLean.Speyer.Structure.Cells
