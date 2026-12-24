module

public import KiwiLean.SpeyerP2bcSupport.P2bChartSplitChoice
public import KiwiLean.SpeyerP2bcSupport.P2bChartStablePermitted
public import KiwiLean.SpeyerP2bcSupport.P2bTransversalLinkEuler
public import KiwiLean.SpeyerP2bcSupport.P2bChartExpectedSign
public import KiwiLean.SpeyerP2bcSupport.P2bDilworthComponents

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Set Matroid
open scoped Classical BigOperators

theorem permitted_factor_card_of_iff {E : Type*} [DecidableEq E]
    (U V : Finset E) (hd : Disjoint U V) (P Q R : Finset E→Prop)
    (H : ∀ X ⊆ U∪V,P X ↔ Q (X∩U) ∧ R (X∩V)) :
    (permitted (U∪V) P).card=(permitted U Q).card*(permitted V R).card := by
  have K : permitted (U∪V) P =
      ((permitted U Q).product (permitted V R)).image (fun xy=>xy.1 ∪ xy.2) := by
    ext X
    constructor
    · intro hx
      obtain ⟨hs,hp⟩ := (mem_permitted _ _ _).mp hx
      obtain ⟨hq,hr⟩ := (H X hs).mp hp
      exact Finset.mem_image.mpr ⟨(X∩U,X∩V),Finset.mem_product.mpr ⟨
        (mem_permitted _ _ _).mpr ⟨Finset.inter_subset_right,hq⟩,
        (mem_permitted _ _ _).mpr ⟨Finset.inter_subset_right,hr⟩⟩,(union_split U V X hs).symm⟩
    · intro hx
      obtain ⟨⟨Y,Z⟩,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy,hz⟩ := Finset.mem_product.mp hp
      obtain ⟨hs,hQ⟩ := (mem_permitted _ _ _).mp hy
      obtain ⟨ht,hR⟩ := (mem_permitted _ _ _).mp hz
      have h := Finset.union_subset_union hs ht
      refine (mem_permitted _ _ _).mpr ⟨h,(H _ h).mpr ?_⟩
      rw [union_restrict_left hd hs ht,Finset.union_comm,union_restrict_left hd.symm ht hs]
      exact ⟨hQ,hR⟩
  rw [K,Finset.card_image_of_injOn (permitted_union_injective U V hd Q R)]
  exact Finset.card_product _ _

theorem chart_split_stable {n : ℕ} (M : Matroid (Fin (n+1))) (hg : M.E=univ)
    (w₁ w₂ : Fin (n+1)→ℝ) (hnl : ∀ e,M.IsNonloop e)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) (U V T : Finset (Fin (n+1)))
    (h : let D := diagonalDilworth M (fun i _=>hnl i)
      RankSplit (zRank D) D.E (U : Set (Fin (n+1))) (V : Set (Fin (n+1)))) :
    stableMixedEuler M w₁ w₂ ∅ ((U∪V).map (chartTagEmbedding T)) =
      stableMixedEuler (M ↾ (U : Set (Fin (n+1)))) w₁ w₂ ∅ (U.map (chartTagEmbedding T)) *
      stableMixedEuler (M ↾ (V : Set (Fin (n+1)))) w₁ w₂ ∅ (V.map (chartTagEmbedding T)) := by
  simp only [chart_stable_signedPermitted]
  let P (X : Finset (Fin (n+1))) := tropicalAllowed M w₁ w₂ X (X∩T)
  let Q (X : Finset (Fin (n+1))) := tropicalAllowed (M ↾ (U : Set (Fin (n+1)))) w₁ w₂ X (X∩T)
  let R (X : Finset (Fin (n+1))) := tropicalAllowed (M ↾ (V : Set (Fin (n+1)))) w₁ w₂ X (X∩T)
  have hd : Disjoint U V := Finset.disjoint_left.mpr
    (fun i hi hj=>Set.disjoint_left.mp h.2.2.1 hi hj)
  have K (X : Finset (Fin (n+1))) (hx : X⊆U∪V) : P X ↔ Q (X∩U) ∧ R (X∩V) := by
    have H := chart_allowed_split M hg w₁ w₂ hnl hgen U V X (X∩T)
      Finset.inter_subset_left h
    change P X ↔ _ at H
    simpa only [Q,R,Finset.inter_right_comm] using H
  exact_mod_cast signedPermittedCount_factor U V hd P Q R (fun X hX=>(K X hX).mp)
    (permitted_factor_card_of_iff U V hd P Q R K)

theorem chart_stable_zero_insufficient_true {n : ℕ} (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (U T : Finset (Fin n))
    (H : ((U∩T).card : ℤ)<zRank M (U : Set (Fin n))) :
    stableMixedEuler (M ↾ (U : Set (Fin n))) w₁ w₂ ∅ (U.map (chartTagEmbedding T))=0 := by
  let L := M ↾ (U : Set (Fin n))
  let E := U.map (chartTagEmbedding T)
  have no : ¬∃ B, L.IsBase B ∧ ∀ i∈B,(false,i)∉E := by
    rintro ⟨B,hB,hav⟩
    have Bsub : B ⊆ (U : Set (Fin n)) := hB.subset_ground
    have P : B⊆↑(U∩T) := by
      intro i hi
      have hU : i∈U := Bsub hi
      apply Finset.mem_inter.mpr
      refine ⟨hU,?_⟩
      by_contra hm
      apply hav i hi
      apply Finset.mem_map.mpr
      refine ⟨i,hU,?_⟩
      change ((decide (i∈T),i) : Bool×Fin n)=(false,i)
      simp [hm]
    have R : zRank L (U : Set (Fin n)) = zCard B := zRank_eq_zCard_of_basis
      ((isBasis_ground_iff).mpr hB)
    have H₀ : zRank L (U : Set (Fin n))=zRank M (U : Set (Fin n)) := by
      rw [zRank,zRank,M.restrict_eRk_eq Subset.rfl]
    have C : zCard B≤zCard (↑(U∩T) : Set (Fin n)) := by
      unfold zCard
      exact_mod_cast ENat.toNat_le_toNat (encard_le_encard P) (finite_encard _)
    have k : zCard (↑(U∩T) : Set (Fin n))=((U∩T).card : ℤ) := by simp only [zCard,encard_coe_eq_coe_finsetCard,ENat.toNat_natCast]
    omega
  have Z := fineTropicalCoefficient_zero_without_avoiding_base L w₁ w₂ E false no
  rw [fineTropicalCoefficient] at Z
  exact (mul_eq_zero.mp Z).resolve_left (pow_ne_zero _ (by norm_num))

#print axioms chart_split_stable
#print axioms chart_stable_zero_insufficient_true
end KiwiLean.Speyer.Structure.Cells
