module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveColoops
public import KiwiLean.SpeyerP2bcSupport.P2bActivityComplex

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

omit [Finite E] in
theorem fundCircuit_same_after_coloop_restrict (D : Matroid E) {F B : Set E}
    (hF : F⊆D.E) (hco : D.E\F⊆D.coloops) (hB : D.IsBase B)
    {e : E} (he : e∈F) (heB : e∉B) :
    (D ↾ F).fundCircuit e (B∩F) = D.fundCircuit e B := by
  let C := D.fundCircuit e B
  have HC : D.IsCircuit C := hB.fundCircuit_isCircuit (hF he) heB
  have cs : C⊆F := by
    intro x hx
    by_contra hn
    have H : D.IsColoop x := hco ⟨HC.subset_ground hx,hn⟩
    exact (isColoop_iff_forall_notMem_isCircuit (HC.subset_ground hx)).mp H HC hx
  have hCR : (D ↾ F).IsCircuit C := (restrict_isCircuit_iff hF).mpr ⟨HC,cs⟩
  have hI : (D ↾ F).Indep (B∩F) := restrict_indep_iff.mpr ⟨hB.indep.inter_right F,inter_subset_right⟩
  have hcont : C⊆insert e (B∩F) := by
    intro x hx
    rcases (mem_insert_iff.mp (D.fundCircuit_subset_insert e B hx)) with h | h
    · exact mem_insert_iff.mpr (Or.inl h)
    · exact mem_insert_iff.mpr (Or.inr ⟨h,cs hx⟩)
  exact (hCR.eq_fundCircuit_of_subset hI hcont).symm

theorem initialDecomposition_same_after_restrict (M : Matroid E) (w : Set E→ℝ)
    (hw : Function.Injective w) {F C : Set E} (hF : F⊆M.E) (hCF : C⊆F)
    (h : ∃ A,circuitDecomposition M C A) :
    initialDecomposition (M ↾ F) w C = initialDecomposition M w C := by
  have K (S : Set E) : circuitDecomposition (M ↾ F) C S ↔ circuitDecomposition M C S := by
    constructor
    · intro H
      exact ⟨H.1.of_isRestriction (restrict_isRestriction _ _ hF),
        H.2.of_isRestriction (restrict_isRestriction _ _ hF)⟩
    · intro H
      exact ⟨H.1.isBasis_restrict_of_subset hCF,H.2.isBasis_restrict_of_subset hCF⟩
  have H := initialDecomposition_spec M w h
  exact initialDecomposition_unique (M ↾ F) w hw ((K _).mpr H.1)
    (fun S hS => H.2 S ((K S).mp hS))

def ActivityOneSide (M D : Matroid E) (w : Set E → ℝ) (side : Bool) (B : Set E) : Prop :=
  D.IsBase B ∧ ∀ e∈D.E\B, (e∈initialDecomposition M w (D.fundCircuit e B) ↔ side=true)

theorem activityOneSide_restrict_iff (M : Matroid E) {F B : Set E} (w : Set E→ℝ)
    (hw : Function.Injective w) (side : Bool) (hF : F⊆M.E)
    (hNL : ∀ e∈M.E,M.IsNonloop e)
    (hFNL : ∀ e∈(M ↾ F).E,(M ↾ F).IsNonloop e)
    (hCo : M.E\F⊆(diagonalDilworth M hNL).coloops)
    (hB : (diagonalDilworth M hNL).IsBase B) :
    ActivityOneSide M (diagonalDilworth M hNL) w side B ↔
      ActivityOneSide (M ↾ F) (diagonalDilworth (M ↾ F) hFNL) w side (B∩F) := by
  let D := diagonalDilworth M hNL
  have res := diagonalDilworth_restrict M hF hNL hFNL
  change D ↾ F = _ at res
  have hBG : B⊆D.E := hB.subset_ground
  have hFD : F⊆D.E := hF
  have P := (coloop_reserve_base_iff D hFD hCo hBG).mp hB
  have heq : D.E\B = (D ↾ F).E\(B∩F) := by
    ext x
    constructor
    · intro hx
      have hxf : x∈F := by
        by_contra hxf
        exact hx.2 (P.2 ⟨hx.1,hxf⟩)
      exact ⟨hxf,fun h => hx.2 h.1⟩
    · rintro ⟨hx,hn⟩
      exact ⟨hFD hx,fun hb=>hn ⟨hb,hx⟩⟩
  have compare (e : E) (he : e∈D.E\B) :
      initialDecomposition (M ↾ F) w ((D ↾ F).fundCircuit e (B∩F)) =
        initialDecomposition M w (D.fundCircuit e B) := by
    have hF' : e∈F := (heq ▸ he).1
    rw [fundCircuit_same_after_coloop_restrict D hFD hCo hB hF' he.2]
    have HC : D.IsCircuit (D.fundCircuit e B) := hB.fundCircuit_isCircuit he.1 he.2
    have cs : D.fundCircuit e B⊆F := by
      intro x hx
      by_contra hn
      have H : D.IsColoop x := hCo ⟨HC.subset_ground hx,hn⟩
      exact (isColoop_iff_forall_notMem_isCircuit (HC.subset_ground hx)).mp H HC hx
    exact initialDecomposition_same_after_restrict M w hw hF cs
      (circuitDecomposition_nonempty M hNL HC)
  rw [←res]
  refine ⟨fun h=>⟨P.1,?_⟩,fun h=>⟨hB,?_⟩⟩
  · intro e he
    have H : e∈D.E\B := heq.symm ▸ he
    rw [compare e H]
    exact h.2 e H
  · intro e he
    have H := h.2 e (heq ▸ he)
    rwa [compare e he] at H

def oneSideBases (M D : Matroid E) (w : Set E→ℝ) (side : Bool) :=
  {B : Set E // ActivityOneSide M D w side B}

noncomputable def activityOneSide_equiv (M : Matroid E) {F : Set E} (w : Set E→ℝ)
    (hw : Function.Injective w) (side : Bool) (hF : F⊆M.E)
    (hNL : ∀ e∈M.E,M.IsNonloop e)
    (hFNL : ∀ e∈(M ↾ F).E,(M ↾ F).IsNonloop e)
    (hCo : M.E\F⊆(diagonalDilworth M hNL).coloops) :
    oneSideBases M (diagonalDilworth M hNL) w side ≃
      oneSideBases (M ↾ F) (diagonalDilworth (M ↾ F) hFNL) w side := by
  let D := diagonalDilworth M hNL
  let G := M.E\F
  have res : D ↾ F = diagonalDilworth (M ↾ F) hFNL := diagonalDilworth_restrict M hF hNL hFNL
  have Ebase (B : Set E) (hB : (diagonalDilworth (M ↾ F) hFNL).IsBase B) :
      D.IsBase (B∪G) := by
    have Bf : B⊆F := hB.subset_ground
    have K : (B∪G)∩F=B := by
      ext x
      have hh := @Bf x
      simp only [G,mem_inter_iff,mem_union,mem_sdiff]
      tauto
    apply (coloop_reserve_base_iff D hF hCo (union_subset (Bf.trans hF) sdiff_subset)).mpr
    change (D ↾ F).IsBase ((B∪G)∩F) ∧ G⊆B∪G
    rw [K,res]
    exact ⟨hB,subset_union_right⟩
  have union_inter_base (B : Set E) (hB : D.IsBase B) : B∩F∪G=B := by
    have P := (coloop_reserve_base_iff D hF hCo hB.subset_ground).mp hB
    refine Subset.antisymm (union_subset inter_subset_left P.2) ?_
    intro x hx
    by_cases h : x∈F
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hB.subset_ground hx,h⟩
  have inter_union_base (B : Set E) (hB : (diagonalDilworth (M ↾ F) hFNL).IsBase B) :
      (B∪G)∩F=B := by
    have H := hB.subset_ground
    ext x
    have hh := @H x
    change x∈B → x∈F at hh
    simp only [G,mem_inter_iff,mem_union,mem_sdiff]
    tauto
  refine ⟨fun B=>⟨B.val∩F,(activityOneSide_restrict_iff M w hw side hF hNL hFNL hCo B.2.1).mp B.2⟩,
    fun B=>⟨B.val∪G,?_⟩,fun B=>Subtype.ext (union_inter_base _ B.2.1),
    fun B=>Subtype.ext (inter_union_base _ B.2.1)⟩
  apply (activityOneSide_restrict_iff M w hw side hF hNL hFNL hCo (Ebase _ B.2.1)).mpr
  rw [inter_union_base _ B.2.1]
  exact B.2

theorem activityOneSide_card_same (M : Matroid E) {F : Set E} (w : Set E→ℝ)
    (hw : Function.Injective w) (side : Bool) (hF : F⊆M.E)
    (hNL : ∀ e∈M.E,M.IsNonloop e)
    (hFNL : ∀ e∈(M ↾ F).E,(M ↾ F).IsNonloop e)
    (hCo : M.E\F⊆(diagonalDilworth M hNL).coloops) :
    Nat.card (oneSideBases M (diagonalDilworth M hNL) w side) =
      Nat.card (oneSideBases (M ↾ F) (diagonalDilworth (M ↾ F) hFNL) w side) :=
  Nat.card_congr (activityOneSide_equiv M w hw side hF hNL hFNL hCo)


#print axioms activityOneSide_restrict_iff
#print axioms activityOneSide_card_same
end KiwiLean.Speyer.Structure.Cells
