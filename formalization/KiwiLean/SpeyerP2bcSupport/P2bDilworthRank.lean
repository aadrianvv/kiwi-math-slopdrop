module

public import KiwiLean.SpeyerP2bcSupport.P2bDilworthMatroid

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set Finset
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

noncomputable def maxDiagonalBlocks (M : Matroid E) (I : Set E) : Finset (Set E) := by
  let : Fintype (Set E) := Fintype.ofFinite _
  exact Finset.univ.filter (diagonalDilworthMaxTight M I)

@[simp] theorem mem_maxDiagonalBlocks {M : Matroid E} {I X : Set E} :
    X∈maxDiagonalBlocks M I ↔ diagonalDilworthMaxTight M I X := by
  unfold maxDiagonalBlocks
  simp

theorem member_maxDiagonalBlock {M : Matroid E} {I : Set E} {e : E}
    (_hI : diagonalDilworthIndep M I) (he : e∈I) (hNL : M.IsNonloop e) :
    ∃ B∈maxDiagonalBlocks M I,e∈B := by
  have H : diagonalDilworthTight M I {e} :=
    ⟨singleton_subset_iff.mpr he,singleton_nonempty _,by simp [zRank,zCard,hNL.eRk_eq]⟩
  obtain ⟨B,hB,hT⟩ := maximal_diagonal_tight_superset H
  exact ⟨B,mem_maxDiagonalBlocks.mpr hT,hB (mem_singleton e)⟩

theorem diagonal_basis_covered_by_max_closures (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {I : Set E} (hI : (diagonalDilworth M hNL).IsBase I) :
    ∀ e∈M.E, ∃ B∈maxDiagonalBlocks M I,e∈M.closure B ∧ (e∈I → e∈B) := by
  have hi := (diagonalDilworth_indep M hNL I).mp hI.indep
  intro e he
  by_cases h : e∈I
  · obtain ⟨B,hB,hE⟩ := member_maxDiagonalBlock hi h (hNL e he)
    have hBM : B⊆M.E := (mem_maxDiagonalBlocks.mp hB).1.1.trans hi.1
    exact ⟨B,hB,M.subset_closure B hBM hE,fun _=>hE⟩
  · have H : ¬diagonalDilworthIndep M (insert e I) := by
      intro g
      have hh := (diagonalDilworth_indep M hNL _).mpr g
      have J := hI.eq_of_subset_indep hh (subset_insert _ _)
      exact h (J ▸ mem_insert _ _)
    obtain ⟨K,hK,heK⟩ := diagonalDilworth_blocking_tight hi he (hNL e he) H
    obtain ⟨B,hKB,hB⟩ := maximal_diagonal_tight_superset hK
    exact ⟨B,mem_maxDiagonalBlocks.mpr hB,M.closure_subset_closure hKB heK,fun hh=>(h hh).elim⟩

theorem maxDiagonalBlocks_rank_sum (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {I : Set E} (hI : diagonalDilworthIndep M I) :
    (∑ B∈maxDiagonalBlocks M I, (2*zRank M B-1))=zCard I := by
  classical
  let F := maxDiagonalBlocks M I
  let κ (X : Set E) : Finset E := (Set.toFinite X).toFinset
  have K (X : Set E) (x : E) : x∈κ X ↔ x∈X := Set.Finite.mem_toFinset _
  have Kcard (X : Set E) : (κ X).card=X.ncard := (Set.ncard_eq_toFinset_card X _).symm
  have hpair : (F : Set (Set E)).PairwiseDisjoint (fun X=>κ X) := by
    intro X hx Y hy hxy
    have H := max_diagonal_blocks_disjoint hI (mem_maxDiagonalBlocks.mp hx) (mem_maxDiagonalBlocks.mp hy) hxy
    exact Finset.disjoint_left.mpr (fun x ha hb=> (Set.disjoint_left.mp H) ((K X x).mp ha) ((K Y x).mp hb))
  have HU : F.biUnion κ=κ I := by
    ext x
    rw [K,Finset.mem_biUnion]
    constructor
    · rintro ⟨B,hB,hx⟩
      exact (mem_maxDiagonalBlocks.mp hB).1.1 ((K B x).mp hx)
    · intro hx
      obtain ⟨B,hB,he⟩ := member_maxDiagonalBlock hI hx (hNL _ (hI.1 hx))
      exact ⟨B,hB,(K B x).mpr he⟩
  calc
    _ = ∑ B∈F,((κ B).card:ℤ) := by
      apply Finset.sum_congr rfl
      intro B hB
      have ht := (mem_maxDiagonalBlocks.mp hB).1.2.2
      rw [Kcard]
      change (B.ncard:ℤ)+1=2*zRank M B at ht
      omega
    _ = _ := by
      rw [←Nat.cast_sum,←Finset.card_biUnion hpair,HU,Kcard]
      rfl

noncomputable def diagonalBlockLabel (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {I : Set E} (hI : (diagonalDilworth M hNL).IsBase I) (e : M.E) :
    {B : Set E // B∈maxDiagonalBlocks M I} :=
  let H := diagonal_basis_covered_by_max_closures M hNL hI e e.property
  ⟨H.choose,H.choose_spec.1⟩

theorem diagonalBlockLabel_contains_iff (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {I : Set E} (hI : (diagonalDilworth M hNL).IsBase I) (e : M.E)
    {B : Set E} (hB : B∈maxDiagonalBlocks M I) (he : e.val∈B) :
    (diagonalBlockLabel M hNL hI e).val=B := by
  let V := diagonalBlockLabel M hNL hI e
  have Em : e.val∈I := (mem_maxDiagonalBlocks.mp hB).1.1 he
  have hV : e.val∈V.val := (diagonal_basis_covered_by_max_closures M hNL hI e e.property).choose_spec.2.2 Em
  by_contra hn
  have H := max_diagonal_blocks_disjoint ((diagonalDilworth_indep M hNL _).mp hI.indep)
    (mem_maxDiagonalBlocks.mp V.property) (mem_maxDiagonalBlocks.mp hB) hn
  exact (Set.disjoint_left.mp H) hV he

theorem diagonalBlockLabel_fiber_rank (M : Matroid E) (hNL : ∀ e∈M.E,M.IsNonloop e)
    {I : Set E} (hI : (diagonalDilworth M hNL).IsBase I)
    (B : {B : Set E // B∈maxDiagonalBlocks M I}) :
    zRank M (Subtype.val '' (diagonalBlockLabel M hNL hI ⁻¹' {B}))=zRank M B.val := by
  let V := Subtype.val '' (diagonalBlockLabel M hNL hI ⁻¹' {B})
  have hBV : B.val⊆V := by
    intro e he
    have hM := ((mem_maxDiagonalBlocks.mp B.property).1.1.trans
      ((diagonalDilworth_indep M hNL _).mp hI.indep).1) he
    exact ⟨⟨e,hM⟩,Subtype.ext (diagonalBlockLabel_contains_iff M hNL hI ⟨e,hM⟩ B.property he),rfl⟩
  have hV : V⊆M.closure B.val := by
    rintro e ⟨j,hj,rfl⟩
    have H : j.val∈M.closure (diagonalBlockLabel M hNL hI j).val :=
      (diagonal_basis_covered_by_max_closures M hNL hI j j.property).choose_spec.2.1
    have E : diagonalBlockLabel M hNL hI j=B := hj
    simpa only [E] using H
  have H := zRank_mono M hV
  change zRank M V≤zRank M (M.closure B.val) at H
  rw [show zRank M (M.closure B.val)=zRank M B.val by simp [zRank]] at H
  exact le_antisymm H (zRank_mono M hBV)

#print axioms maxDiagonalBlocks_rank_sum
#print axioms diagonalBlockLabel_fiber_rank
end KiwiLean.Speyer.Structure.Penultimate
