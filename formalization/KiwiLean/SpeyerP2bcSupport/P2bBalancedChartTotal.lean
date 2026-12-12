module

public import KiwiLean.SpeyerP2bcSupport.P2bBalancedColorSupport

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

theorem transversalLabel_injective {n : ℕ} (T : Finset (Fin n)) :
    Function.Injective (transversalLabel T) := fun _ _ h => congrArg Prod.snd h

theorem transversal_card {n : ℕ} (T : Finset (Fin n)) :
    (Finset.univ.image (transversalLabel T)).card=n := by
  rw [Finset.card_image_of_injective _ (transversalLabel_injective T),Finset.card_univ,Fintype.card_fin]

noncomputable def chartTransversalEquiv (n : ℕ) :
    Finset (Fin n) ≃ {A : Finset (Bool×Fin n) // A.card=n ∧ ∀ i,¬((true,i)∈A ∧ (false,i)∈A)} where
  toFun T := ⟨Finset.univ.image (transversalLabel T),transversal_card T,fun i h =>
    (transversal_false_mem T i).mp h.2 ((transversal_true_mem T i).mp h.1)⟩
  invFun A := Finset.univ.filter (fun i=>(true,i)∈A.val)
  left_inv T := by
    ext i
    change i ∈ Finset.univ.filter (fun j => (true,j) ∈ Finset.univ.image (transversalLabel T)) ↔ i∈T
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,transversal_true_mem]
  right_inv A := by
    apply Subtype.ext
    have H := chart_full_transversal A.val A.property.1 A.property.2
    change Finset.univ.image (transversalLabel (Finset.univ.filter (fun i => (true,i)∈A.val)))=A.val
    have E : transversalLabel (Finset.univ.filter (fun i => (true,i)∈A.val)) =
        fun i => (decide ((true,i)∈A.val),i) := by
      funext i
      simp only [transversalLabel,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [E]
    exact H.symm

theorem chartColorCount_transversal_true {n : ℕ} (T : Finset (Fin n)) :
    chartColorCount true (Finset.univ.image (transversalLabel T))=T.card := by
  have H : Finset.univ.image (transversalLabel T) = Finset.univ.map (chartTagEmbedding T) := by
    rw [Finset.map_eq_image]
    rfl
  rw [H,chartTag_true_count,Finset.univ_inter]

theorem rankTop_balanced_euler {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hm : CircuitConnected M) (hc : cleanGround M) (hbal : n+2=2*M.eRank.toNat)
    (w₁ w₂ : Fin (n+2)→ℝ) (hgen : LinearIndependent ℚ (w₂-w₁)) :
    rankTop M =
      -(∑ T : Finset (Fin (n+2)), (stableMixedEuler M w₁ w₂ ∅
        (Finset.univ.image (transversalLabel T)) : ℝ)) := by
  let r := M.eRank.toNat
  let c := M✶.eRank.toNat
  let Z := standardCharacters (n+2)
  let ht := standardCharacters_injective (n+2)
  have hc' : c=r := by
    have H := chart_rank_corank M hg
    change r+c=n+2 at H
    change n+2=2*r at hbal
    omega
  have hn := chart_rank_corank M hg
  change r+c=n+2 at hn
  obtain ⟨R,hFaces,hDemands⟩ := chart_common_box M w₁ w₂
  have J := rankTop_diagonalExterior M hg hm hc Z ht
  change (((diagonalExteriorSum Z ht M hg).coeff c).coeff r) =
    (-1:ℝ)^(r+c+1)*(∏ x,(Z x:ℝ))*rankTop M at J
  rw [chartPoly_eq_diagonalExterior M hg w₁ w₂ _ _ hgen hFaces Z ht,
    chartPoly_coefficient M w₁ w₂ _ _ hDemands] at J
  let good (A : Finset (Bool×Fin (n+2))) : Prop := A.card=n+2 ∧
    ∀ i, ¬((true,i)∈A ∧ (false,i)∈A)
  let summand (A : Finset (Bool×Fin (n+2))) : ℝ :=
    if chartColorCount true A=r ∧ chartColorCount false A=c then
      (stableMixedEuler M w₁ w₂ ∅ A:ℝ)*(∏ a∈A,(minusTorus Z a.2:ℝ)) else 0
  change (∑ A, summand A) = _ at J
  have Hs : (∑ A, summand A) = ∑ A : {A // good A}, summand A := by
    rw [←Finset.sum_filter_of_ne (p:=good)]
    · exact Finset.sum_subtype _ (by simp [good]) _
    · intro A _ A0
      unfold good
      unfold summand at A0
      split_ifs at A0 with hh
      · refine ⟨by rw [←chartColorCount_total,hh.1,hh.2,hn],?_⟩
        intro i hd
        have hei : M.IsNonloop i := (hc i (hg ▸ mem_univ i)).1
        rw [stableMixedEuler_zero_for_unlabelled M w₁ w₂ hei ∅ A hd.1 hd.2,Rat.cast_zero,zero_mul] at A0
        exact A0 rfl
      · exact (A0 rfl).elim
  rw [Hs,←(chartTransversalEquiv (n+2)).sum_comp (fun A => summand A)] at J
  have heven : (-1:ℝ)^(n+2)=1 := by rw [hbal,pow_mul]; norm_num
  have P (T : Finset (Fin (n+2))) : summand (Finset.univ.image (transversalLabel T)) =
    (stableMixedEuler M w₁ w₂ ∅ (Finset.univ.image (transversalLabel T)):ℝ) * ∏ x,(Z x:ℝ) := by
    let A := Finset.univ.image (transversalLabel T)
    have hA : A.card=n+2 := transversal_card T
    have ht' : chartColorCount true A=T.card := chartColorCount_transversal_true T
    have H := chartColorCount_total A
    rw [hA,ht'] at H
    by_cases h : T.card=r
    · have h' : chartColorCount false A=c := by omega
      unfold summand
      rw [ite_eq_left ⟨ht'.trans h,h'⟩]
      congr 1
      change ∏ a∈A,(minusTorus Z a.2:ℝ) = _
      rw [Finset.prod_image (fun _ _ _ _ h => transversalLabel_injective T h)]
      simp only [transversalLabel,minusTorus,Units.val_neg,Finset.prod_neg,Finset.card_univ,
        Fintype.card_fin,heven,one_mul]
    · have h' := transversal_euler_zero_if_bad_color_count M hbal w₁ w₂ T h
      have hcnd : ¬(chartColorCount true A=r ∧ chartColorCount false A=c) := fun hh=>h (ht'.symm.trans hh.1)
      simp [summand,A,hcnd,h']
  change (∑ T, summand (Finset.univ.image (transversalLabel T))) = _ at J
  simp_rw [P] at J
  rw [←Finset.sum_mul,hn,pow_succ,heven,one_mul,neg_mul] at J
  have hz : (∏ x,(Z x:ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _=>(Z x).ne_zero)
  apply (mul_left_inj' hz).mp
  linear_combination J

#print axioms rankTop_balanced_euler
end KiwiLean.Speyer.Structure.Cells
