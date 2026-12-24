module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalHall
public import KiwiLean.SpeyerP2bcSupport.P2bSaturatedCuts

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators ENat

variable {E : Type} [Finite E]

theorem indep_full_zCard_isBase (M : Matroid E) {X : Set E} (hI : M.Indep X)
    (h : zCard X=zRank M M.E) : M.IsBase X := by
  apply hI.isBase_of_eRk_ge (Set.toFinite _)
  rw [hI.eRk_eq_encard]
  obtain ⟨B,hB⟩ := M.exists_isBase
  have K := h.trans (card_base_to_rank M hB).symm
  have c : X.ncard=B.ncard := by simpa only [zCard_ncard,Int.ofNat_inj] using K
  rw [←hB.encard_eq_eRank,
    ←ENat.natCast_toNat_eq_self.mpr (Set.toFinite X).encard_lt_top.ne,
    ←ENat.natCast_toNat_eq_self.mpr (Set.toFinite B).encard_lt_top.ne]
  exact_mod_cast c.symm.le

theorem injective_labeled_base_optimal (M : Matroid E) (w p : E→ℝ) {B : Set E}
    (hB : M.IsBase B) (hL : B⊆tropicalLabel M w p)
    (hI : InjOn (fun i=>p i+w i) B) :
    ∀ A,M.IsBase A→baseScore (fun i=>p i+w i) A≤baseScore (fun i=>p i+w i) B := by
  let s := fun i=>p i+w i
  obtain ⟨U,hU,hmax⟩ := optimal_base_exists M s
  have hCard : B.ncard=U.ncard := by
    simpa only [zCard_ncard,Int.ofNat_inj] using (card_base_to_rank M hB).trans (card_base_to_rank M hU).symm
  have hBU : s '' B⊆s '' U := by
    rintro x ⟨i,hi,rfl⟩
    exact optimal_base_has_label_level M w p hU hmax (hL hi)
  have hK : (s '' U).ncard≤U.ncard := Set.ncard_image_le (Set.toFinite U)
  have eq : s '' B=s '' U := Set.eq_of_subset_of_ncard_le hBU
    (by rwa [hI.ncard_image,hCard]) (Set.toFinite _)
  have hUinj : InjOn s U := Set.injOn_of_ncard_image_eq
    (by rw [←eq,hI.ncard_image,hCard]) (Set.toFinite U)
  have hScore : baseScore s B=baseScore s U := by
    rw [score_eq_sum_levels s hI,score_eq_sum_levels s hUinj]
    congr 1
    ext x
    simp only [Set.Finite.mem_toFinset,eq]
  intro A hA
  exact hScore.symm ▸ hmax A hA

theorem circuit_label_partition_optimal (M : Matroid E) (w₁ w₂ p : E→ℝ) {e : E}
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) (hcard : zCard M.E=2*zRank M M.E)
    (h₁ : M.E\{e}⊆tropicalLabel M w₁ p) (h₂ : M.E\{e}⊆tropicalLabel M w₂ p)
    (first : Bool) (he₁ : first=true → e∈tropicalLabel M w₁ p) (he₂ : first=false → e∈tropicalLabel M w₂ p) :
    ∃ A B, M.IsBase A ∧ M.IsBase B ∧ Disjoint A B ∧ A∪B=M.E ∧
      (∀ U,M.IsBase U→baseScore (fun i=>p i+w₁ i) U≤baseScore (fun i=>p i+w₁ i) A) ∧
      (∀ U,M.IsBase U→baseScore (fun i=>p i+w₂ i) U≤baseScore (fun i=>p i+w₂ i) B) := by
  let a := fun i=>p i+w₁ i
  let b := fun i=>p i+w₂ i
  have eq : (fun i=>a i-b i)=(fun i=>w₁ i-w₂ i) := by funext i; dsimp [a,b]; ring
  obtain ⟨f,hf,hs⟩ := match_two_levels_with_one_single a b (C:=M.E) (e:=e) (eq.symm ▸ hgen) first
  let X : Set E := {i | ∃ hi : i∈M.E, f ⟨i,hi⟩=Sum.inl (a i)}
  let Y : Set E := {i | ∃ hi : i∈M.E, f ⟨i,hi⟩=Sum.inr (b i)}
  have hxL : X⊆tropicalLabel M w₁ p := by
    rintro i ⟨hi,hf'⟩
    obtain (⟨_,H⟩|⟨H,_⟩) := hs ⟨i,hi⟩
    · rcases H with H|H
      · exact h₁ ⟨hi,H⟩
      · by_cases ne : i=e
        · exact ne.symm ▸ he₁ H
        · exact h₁ ⟨hi,ne⟩
    · rw [hf'] at H
      cases H
  have hyL : Y⊆tropicalLabel M w₂ p := by
    rintro i ⟨hi,hf'⟩
    obtain (⟨H,_⟩|⟨_,H⟩) := hs ⟨i,hi⟩
    · rw [hf'] at H
      cases H
    · rcases H with H|H
      · exact h₂ ⟨hi,H⟩
      · by_cases ne : i=e
        · exact ne.symm ▸ he₂ H
        · exact h₂ ⟨hi,ne⟩
  have xInj : InjOn a X := by
    rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩ heq
    have H : f ⟨u,hu⟩=f ⟨v,hv⟩ := by rw [hu',hv',heq]
    exact congrArg Subtype.val (hf H)
  have yInj : InjOn b Y := by
    rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩ heq
    have H : f ⟨u,hu⟩=f ⟨v,hv⟩ := by rw [hu',hv',heq]
    exact congrArg Subtype.val (hf H)
  have hd : Disjoint X Y := by
    refine Set.disjoint_left.mpr ?_
    rintro i ⟨hi,hx⟩ ⟨_,hy⟩
    have H := hx.symm.trans hy
    cases H
  have hU : X∪Y=M.E := by
    ext i
    constructor
    · rintro (⟨H,_⟩|⟨H,_⟩) <;> exact H
    · intro hi
      obtain (⟨H,_⟩|⟨H,_⟩) := hs ⟨i,hi⟩
      · exact Or.inl ⟨hi,H⟩
      · exact Or.inr ⟨hi,H⟩
  have XI := tropical_injective_labels_indep M w₁ p hxL xInj
  have YI := tropical_injective_labels_indep M w₂ p hyL yInj
  have cx := indep_card_le_rank XI XI.subset_ground
  have cy := indep_card_le_rank YI YI.subset_ground
  have cU : zCard X+zCard Y=zCard M.E := by
    simp only [zCard_ncard]
    exact_mod_cast show X.ncard+Y.ncard=M.E.ncard by rw [← Set.ncard_union_eq hd,hU]
  have XB := indep_full_zCard_isBase M XI (by omega)
  have YB := indep_full_zCard_isBase M YI (by omega)
  exact ⟨X,Y,XB,YB,hd,hU,injective_labeled_base_optimal M w₁ p XB hxL xInj,
    injective_labeled_base_optimal M w₂ p YB hyL yInj⟩

#print axioms circuit_label_partition_optimal
end KiwiLean.Speyer.Structure.Penultimate
