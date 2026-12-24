module

public import KiwiLean.SpeyerP2bcSupport.P2bDilworthTight

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set Finset
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

def diagonalDilworthMaxTight (M : Matroid E) (I X : Set E) : Prop :=
  diagonalDilworthTight M I X ∧ ∀ Y, X⊆Y → diagonalDilworthTight M I Y → Y=X

theorem maximal_diagonal_tight_superset {M : Matroid E} {I X : Set E}
    (hX : diagonalDilworthTight M I X) :
    ∃ B, X⊆B ∧ diagonalDilworthMaxTight M I B := by
  let : Fintype (Set E) := Fintype.ofFinite _
  let F : Finset (Set E) := univ.filter (fun B=>X⊆B ∧ diagonalDilworthTight M I B)
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image F Set.ncard
    (⟨X, by simp [F,hX]⟩ : F.Nonempty)
  have hb := (Finset.mem_filter.mp hB).2
  refine ⟨B,hb.1,hb.2,fun Y hBY hY=>?_⟩
  have H : Y∈F := Finset.mem_filter.mpr ⟨mem_univ _,hb.1.trans hBY,hY⟩
  exact (Set.eq_of_subset_of_ncard_le hBY (hmax _ H)).symm

theorem max_diagonal_blocks_disjoint {M : Matroid E} {I A B : Set E} (hI : diagonalDilworthIndep M I)
    (hA : diagonalDilworthMaxTight M I A) (hB : diagonalDilworthMaxTight M I B) (hne : A≠B) :
    Disjoint A B := by
  by_contra hn
  have hN : (A∩B).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hn
  have H := diagonalDilworthTight_union hI hA.1 hB.1 hN
  exact hne ((hA.2 (A∪B) subset_union_left H).symm.trans (hB.2 _ subset_union_right H))

theorem diagonalDilworth_augment (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {I J : Set E} (hI : diagonalDilworthIndep M I) (hJ : diagonalDilworthIndep M J)
    (hcard : I.ncard<J.ncard) :
    ∃ e∈J\I, diagonalDilworthIndep M (insert e I) := by
  classical
  by_contra! h
  let : Fintype (Set E) := Fintype.ofFinite _
  let B : Finset (Set E) := univ.filter (diagonalDilworthMaxTight M I)
  let κ (X : Set E) : Finset E := (Set.toFinite X).toFinset
  have K (X : Set E) (x : E) : x∈κ X ↔ x∈X := Set.Finite.mem_toFinset _
  have Kcard (X : Set E) : (κ X).card=X.ncard := (Set.ncard_eq_toFinset_card X _).symm
  have Bspec (X : Set E) : X∈B ↔ diagonalDilworthMaxTight M I X := by simp [B]
  have hpair : (B : Set (Set E)).PairwiseDisjoint (fun X=>κ X) := by
    intro X hx Y hy hxy
    have H := max_diagonal_blocks_disjoint hI ((Bspec X).mp hx) ((Bspec Y).mp hy) hxy
    exact Finset.disjoint_left.mpr (fun x ha hb=> (Set.disjoint_left.mp H) ((K X x).mp ha) ((K Y x).mp hb))
  have hSum : (∑ X∈B,(κ X).card)≤I.ncard := by
    rw [←Finset.card_biUnion hpair]
    have hn : (κ I).card=I.ncard := Kcard I
    rw [←hn]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨X,hX,hx⟩ := Finset.mem_biUnion.mp hx
    exact (K I x).mpr (((Bspec X).mp hX).1.1 ((K X x).mp hx))
  have hN (X : Set E) (hx : X∈B) : (κ (J∩M.closure X)).card≤(κ X).card := by
    classical
    have ht := ((Bspec X).mp hx).1.2.2
    have hcl : zRank M (M.closure X)=zRank M X := by simp [zRank]
    have hle := zRank_mono M (inter_subset_right : J∩M.closure X⊆M.closure X)
    by_cases hn : (J∩M.closure X).Nonempty
    · have hJ' := hJ.2 _ inter_subset_left hn
      rw [Kcard,Kcard]
      change (X.ncard:ℤ)+1=2*zRank M X at ht
      change ((J∩M.closure X).ncard:ℤ)+1≤2*zRank M (J∩M.closure X) at hJ'
      rw [hcl] at hle
      omega
    · have He := not_nonempty_iff_eq_empty.mp hn
      simp [κ,He]
  have hCover : κ J ⊆ B.biUnion (fun X=>κ (J∩M.closure X)) := by
    intro e he
    have heJ := (K J e).mp he
    have heM := hJ.1 heJ
    have H : ∃ X, diagonalDilworthTight M I X ∧ e∈M.closure X := by
      by_cases heI : e∈I
      · refine ⟨{e},⟨singleton_subset_iff.mpr heI,singleton_nonempty _,?_⟩,
          M.subset_closure {e} (singleton_subset_iff.mpr heM) (mem_singleton e)⟩
        have hN := (hNL e heM).eRk_eq
        simp [zCard,zRank,hN]
      · exact diagonalDilworth_blocking_tight hI heM (hNL e heM) (h e ⟨heJ,heI⟩)
    obtain ⟨X,hX,hXe⟩ := H
    obtain ⟨V,hXV,hV⟩ := maximal_diagonal_tight_superset hX
    exact Finset.mem_biUnion.mpr ⟨V,(Bspec V).mpr hV,
      (K _ _).mpr ⟨heJ,M.closure_subset_closure hXV hXe⟩⟩
  have calcCard : J.ncard≤I.ncard := by
    rw [←Kcard J]
    exact ((Finset.card_le_card hCover).trans Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum hN).trans hSum)
  omega

noncomputable def diagonalDilworth (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e) : Matroid E :=
  (IndepMatroid.ofFinite (Set.toFinite M.E) (diagonalDilworthIndep M)
    (⟨empty_subset _,by simp⟩)
    (fun {_ _} hj hij=>diagonalDilworthIndep_subset hj hij)
    (fun {_ _} hi hj hlt=>by obtain ⟨e,he,h⟩ := diagonalDilworth_augment M hNL hi hj hlt; exact ⟨e,he.1,he.2,h⟩)
    (fun {_} h=>h.1)).matroid

@[simp] theorem diagonalDilworth_indep (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e) (I : Set E) :
    (diagonalDilworth M hNL).Indep I ↔ diagonalDilworthIndep M I := Iff.rfl

#print axioms diagonalDilworth
end KiwiLean.Speyer.Structure.Penultimate
