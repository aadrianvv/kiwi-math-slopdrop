module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualCollision
public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesBasis

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Matroid Set
open scoped Classical
variable {n : ℕ}

noncomputable def greedyPrefixSet (M : Matroid (Fin n)) (s : FinOrder n) (k : ℕ) :
    Set (Fin n) := {x | atPos s x < k ∧ orderBasisFlag M s (s.symm x) = true}

theorem greedyPrefixSet_lastBase (M : Matroid (Fin n)) (s : FinOrder n) (hG : M.E = univ)
    (k : ℕ) (hk : k≤n) : M.IsBasis (greedyPrefixSet M s k) (orderPrefixSet s k) := by
  induction k with
  | zero =>
    have h₁ : greedyPrefixSet M s 0 = ∅ := by ext x; simp [greedyPrefixSet]
    have h₂ : orderPrefixSet s 0 = ∅ := by ext x; simp [orderPrefixSet]
    rw [h₁,h₂]
    exact M.empty_indep.isBasis_self
  | succ k ih =>
    let p : Fin n := ⟨k,by omega⟩
    let x := s p
    have H := ih (by omega)
    have hpos : atPos s x = k := by simp [x,p,atPos]
    have hx : x ∈ M.E := by simp [hG]
    have hxU : x ∉ orderPrefixSet s k := by change ¬ atPos s x < k; rw [hpos]; exact Nat.lt_irrefl _
    have ht : orderPrefixSet s (k+1) = insert x (orderPrefixSet s k) := orderPrefix_succ s p
    have hflag : orderBasisFlag M s p = true ↔ x ∉ M.closure (orderPrefixSet s k) := by
      change takes M (orderPrefixSet s k) x = true ↔ _
      unfold takes
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      constructor
      · intro hh hc
        have hR : M.eRk (insert x (orderPrefixSet s k)) = M.eRk (orderPrefixSet s k) := by
          rw [← M.eRk_closure_eq (insert x _),M.closure_insert_eq_of_mem_closure hc,M.eRk_closure_eq]
        exact hh.ne (by unfold zRank; rw [hR])
      · intro hc
        have H' := eRk_insert_eq_add_one ⟨hx,hc⟩
        unfold zRank
        rw [H',ENat.toNat_add (finite_eRk _ _) (by simp)]
        simp
    rw [ht]
    by_cases h : orderBasisFlag M s p = true
    · have hset : greedyPrefixSet M s (k+1) = insert x (greedyPrefixSet M s k) := by
        ext y
        change (atPos s y < k+1 ∧ orderBasisFlag M s (s.symm y)=true) ↔ _
        have hy : atPos s y = k ↔ y=x := by
          constructor
          · intro h'
            have hh : s.symm y=p := Fin.ext h'
            dsimp [x]
            rw [← hh,s.apply_symm_apply]
          · rintro rfl; exact hpos
        by_cases hy' : y=x
        · subst y
          simp [hpos,x,h]
        · have hz := fun hp => hy' (hy.mp hp)
          simp only [mem_insert_iff,hy',false_or,greedyPrefixSet,mem_ofPred_eq]
          have he : atPos s y < k+1 ↔ atPos s y < k := by omega
          rw [he]
      rw [hset]
      exact H.insert_isBasis_insert_of_notMem_closure
        (by rw [H.closure_eq_closure]; exact hflag.mp h) hx
    · have xc : x ∈ M.closure (orderPrefixSet s k) := by
        by_contra hn
        exact h (hflag.mpr hn)
      have hset : greedyPrefixSet M s (k+1) = greedyPrefixSet M s k := by
        ext y
        change (atPos s y < k+1 ∧ orderBasisFlag M s (s.symm y)=true) ↔
          (atPos s y < k ∧ orderBasisFlag M s (s.symm y)=true)
        by_cases he : atPos s y=k
        · have hh : s.symm y=p := Fin.ext he
          rw [hh]
          simp [h]
        · have hh : atPos s y < k+1 ↔ atPos s y < k := by omega
          rw [hh]
      rw [hset]
      apply (isBasis_iff_indep_closure).mpr
      refine ⟨H.indep,insert_subset ?_ ?_,H.subset.trans (subset_insert _ _)⟩
      · rwa [H.closure_eq_closure]
      · exact (isBasis_iff_indep_closure.mp H).2.1

theorem greedyFullBase (M : Matroid (Fin n)) (s : FinOrder n) (hG : M.E = univ) :
    M.IsBase (greedyPrefixSet M s n) := by
  have H := greedyPrefixSet_lastBase M s hG n le_rfl
  have h : orderPrefixSet s n = M.E := by
    rw [hG]
    ext x
    exact ⟨fun _ => trivial,fun _ => (s.symm x).isLt⟩
  rwa [h,isBasis_ground_iff] at H

#print axioms greedyFullBase

theorem greedyFullBase_inter_prefix (M : Matroid (Fin n)) (s : FinOrder n) (hG : M.E = univ)
    (k : ℕ) (hk : k≤n) :
    M.IsBasis (greedyPrefixSet M s n ∩ orderPrefixSet s k) (orderPrefixSet s k) := by
  have H := greedyPrefixSet_lastBase M s hG k hk
  have h : greedyPrefixSet M s n ∩ orderPrefixSet s k = greedyPrefixSet M s k := by
    ext x
    change (atPos s x < n ∧ orderBasisFlag M s (s.symm x) = true) ∧ atPos s x < k ↔
      atPos s x < k ∧ orderBasisFlag M s (s.symm x) = true
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨lt_of_lt_of_le h.1 hk,h.2⟩,h.1⟩⟩
  rwa [h]

#print axioms greedyFullBase_inter_prefix

theorem basis_prefix_card_le (M : Matroid (Fin n)) (s : FinOrder n) {B : Set (Fin n)}
    (hB : M.IsBase B) (k : ℕ) :
    zCard (B ∩ orderPrefixSet s k) ≤ zRank M (orderPrefixSet s k) := by
  rw [← zRank_eq_zCard_of_basis (hB.indep.inter_right _).isBasis_self]
  exact zRank_mono M inter_subset_right

theorem prefix_card_insert (s : FinOrder n) (B : Set (Fin n)) (k : Fin n) :
    zCard (B ∩ orderPrefixSet s (k.val+1)) =
      zCard (B ∩ orderPrefixSet s k.val) + if s k ∈ B then 1 else 0 := by
  classical
  rw [orderPrefix_succ s k]
  have hn : s k ∉ orderPrefixSet s k.val := by simp [orderPrefixSet,atPos]
  by_cases h : s k ∈ B
  · have H : B ∩ insert (s k) (orderPrefixSet s k.val) =
        insert (s k) (B ∩ orderPrefixSet s k.val) := by
      ext x
      simp only [mem_inter_iff,mem_insert_iff]
      have h' : x=s k → x∈B := fun h₀ => h₀.symm ▸ h
      tauto
    rw [H,zCard_insert (fun h => hn h.2),ite_eq_left h]
  · have H : B ∩ insert (s k) (orderPrefixSet s k.val) =
        B ∩ orderPrefixSet s k.val := by
      ext x
      simp only [mem_inter_iff,mem_insert_iff]
      have h' : x=s k → x∉B := fun h₀ => h₀.symm ▸ h
      tauto
    rw [H,ite_eq_right h,add_zero]

theorem basis_unique_of_prefix_ranks (M : Matroid (Fin n)) (s : FinOrder n)
    (hG : M.E = univ) (B : Set (Fin n))
    (h : ∀ k≤n, zCard (B ∩ orderPrefixSet s k) = zRank M (orderPrefixSet s k)) :
    B = greedyPrefixSet M s n := by
  classical
  ext x
  let k := s.symm x
  have hk : s k=x := s.apply_symm_apply x
  have h₀ := h k.val k.isLt.le
  have h₁ := h (k.val+1) k.isLt
  have g₀ := (zRank_eq_zCard_of_basis (greedyFullBase_inter_prefix M s hG k.val k.isLt.le)).symm
  have g₁ := (zRank_eq_zCard_of_basis (greedyFullBase_inter_prefix M s hG (k.val+1) k.isLt)).symm
  rw [prefix_card_insert s B k,hk] at h₁
  rw [prefix_card_insert s _ k,hk] at g₁
  by_cases hx : x ∈ B <;> by_cases hy : x ∈ greedyPrefixSet M s n
  all_goals simp only [hx,hy,ite_true,ite_false] at h₁ g₁ ⊢
  all_goals first | tauto | omega

theorem distinct_base_has_smaller_prefix (M : Matroid (Fin n)) (s : FinOrder n)
    (hG : M.E = univ) {B : Set (Fin n)} (hB : M.IsBase B)
    (hne : B ≠ greedyPrefixSet M s n) :
    ∃ k ≤ n, zCard (B ∩ orderPrefixSet s k) < zRank M (orderPrefixSet s k) := by
  by_contra! h
  apply hne
  exact basis_unique_of_prefix_ranks M s hG B
    (fun k hk => (basis_prefix_card_le M s hB k).antisymm (h k hk))

#print axioms basis_unique_of_prefix_ranks
#print axioms distinct_base_has_smaller_prefix
end KiwiLean.Speyer.Structure
