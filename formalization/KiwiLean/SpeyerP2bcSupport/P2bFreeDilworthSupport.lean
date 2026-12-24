module

public import KiwiLean.SpeyerP2bcSupport.P2bTopColoop
public import KiwiLean.SpeyerP2bcSupport.P2bFreeCrowd

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

private theorem enat_toNat_min_fin {a b : ℕ∞} (ha : a≠⊤) (hb : b≠⊤) :
    (min a b).toNat = min a.toNat b.toNat := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (ENat.toNat_le_toNat h hb)]
  · rw [min_eq_right h,min_eq_right (ENat.toNat_le_toNat h ha)]

theorem free_zRank_formula {n : ℕ} (M : Matroid (Fin n)) (hg : M.E=univ) (X : Set (Fin (n+1))) :
    zRank (addFreePoint M) X =
      min (zRank M M.E) (zRank M (Fin.castSucc ⁻¹' X)+if Fin.last n∈X then 1 else 0) := by
  unfold zRank
  rw [addFreePoint_eRk M hg,eRk_ground]
  by_cases h : Fin.last n∈X
  · rw [ite_eq_left h,ite_eq_left h,enat_toNat_min_fin (by simp) (by simp),
      ENat.toNat_add (finite_eRk M _) (by simp)]
    simp
  · rw [ite_eq_right h,ite_eq_right h,add_zero,add_zero,enat_toNat_min_fin (by simp) (finite_eRk M _)]
    simp

theorem free_zCard_formula {n : ℕ} (X : Set (Fin (n+1))) :
    zCard X=zCard (Fin.castSucc ⁻¹' X)+(if Fin.last n∈X then 1 else 0) := by
  let I := Fin.castSucc ⁻¹' X
  have H : X = (Fin.castSucc '' I) ∪ (X∩{Fin.last n}) := by
    ext x; refine Fin.lastCases ?_ (fun i=>?_) x
    · simp [I]
    · simp [I]
  have hd : Disjoint (Fin.castSucc '' I) (X∩{Fin.last n}) := by
    apply disjoint_left.mpr
    rintro x ⟨i,_,rfl⟩ ⟨_,h⟩
    simp at h
  have C : zCard (Fin.castSucc '' I)=zCard I := by
    change ((Fin.castSucc '' I).ncard : ℤ)=(I.ncard : ℤ)
    rw [ncard_image_of_injective _ (Fin.castSucc_injective _)]
  have card : zCard (X∩{Fin.last n})=(if Fin.last n∈X then 1 else 0) := by
    by_cases h : Fin.last n∈X
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr h)]
      simp [zCard,h]
    · have hI : X∩{Fin.last n}=∅ := by simp [h]
      simp [zCard,hI,h]
  nth_rw 1 [H]
  rw [zCard_union hd,C,card]

theorem freeDilworth_old_indep_iff {n : ℕ} (M : Matroid (Fin n)) (hg : M.E=univ)
    (hn : ∀ i∈M.E,M.IsNonloop i)
    (hn' : ∀ i∈(addFreePoint M).E,(addFreePoint M).IsNonloop i)
    (I : Set (Fin n)) :
    (diagonalDilworth (addFreePoint M) hn').Indep (Fin.castSucc '' I) ↔
      (diagonalDilworth M hn).Indep I := by
  rw [diagonalDilworth_indep,diagonalDilworth_indep]
  constructor
  · intro h
    refine ⟨hg.symm ▸ subset_univ _,fun X hX he=>?_⟩
    have H := h.2 _ (image_mono hX) (he.image Fin.castSucc)
    have hno : Fin.last n∉Fin.castSucc '' X := by simp
    rw [free_zRank_formula M hg,free_zCard_formula,ite_eq_right hno,add_zero,
      (Fin.castSucc_injective _).preimage_image] at H
    exact H.trans (by have R := min_le_right (zRank M M.E) (zRank M X); omega)
  · intro h
    refine ⟨(addFreePoint_ground M hg).symm ▸ subset_univ _,fun X hX he=>?_⟩
    have hno : Fin.last n∉X := fun he => (by simpa using hX he)
    let Y := Fin.castSucc ⁻¹' X
    have hy : Y⊆I := by
      intro i hi
      have g := hX hi
      obtain ⟨j,hj,hji⟩ := g
      exact Fin.castSucc_injective _ hji ▸ hj
    have H : X=Fin.castSucc '' Y := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := hX hx
        exact mem_image_of_mem _ hx
      · exact image_preimage_subset _ _
    have hyn : Y.Nonempty := by
      rw [H] at he
      exact he.of_image
    have K := h.2 _ hy hyn
    have R := zRank_mono M (hg.symm ▸ subset_univ Y)
    rw [free_zRank_formula M hg,free_zCard_formula,ite_eq_right hno,add_zero,add_zero,
      min_eq_right R]
    exact K

theorem freeDilworth_mark_coloop_if_deficient {n : ℕ} (M : Matroid (Fin n)) (hg : M.E=univ)
    (hn : ∀ i∈M.E,M.IsNonloop i)
    (hn' : ∀ i∈(addFreePoint M).E,(addFreePoint M).IsNonloop i)
    (hr : 0<zRank M M.E)
    (hD : zRank (diagonalDilworth M hn) M.E < 2*zRank M M.E-1) :
    (diagonalDilworth (addFreePoint M) hn').IsColoop (Fin.last n) := by
  let D := diagonalDilworth M hn
  let S := diagonalDilworth (addFreePoint M) hn'
  rw [isColoop_iff_forall_mem_isBase]
  intro B hB
  by_contra hb
  let I := Fin.castSucc ⁻¹' B
  have E : B=Fin.castSucc '' I := by
    ext x
    refine Fin.lastCases ?_ (fun i=>?_) x
    · simp [hb]
    · simp [I]
  have HI : D.Indep I := (freeDilworth_old_indep_iff M hg hn hn' I).mp (E ▸ hB.indep)
  have HIcard : zCard I ≤ zRank D M.E := indep_card_le_rank HI (hg.symm ▸ subset_univ _)
  have sub : insert (Fin.last n) B⊆S.E := by
    change _⊆(addFreePoint M).E
    rw [addFreePoint_ground M hg]
    exact subset_univ _
  have K : S.Indep (insert (Fin.last n) B) := by
    apply (diagonalDilworth_indep (addFreePoint M) hn' _).mpr
    refine ⟨sub,fun X hX hXne=>?_⟩
    let Y := Fin.castSucc ⁻¹' X
    have hY : Y⊆I := by
      intro i hi
      have H := hX hi
      exact (mem_insert_iff.mp H).resolve_left (by simp)
    have cardY : zCard Y≤zCard I := by
      exact Int.ofNat_le.mpr (ENat.toNat_le_toNat (encard_le_encard hY) (finite_encard _))
    have rY : zRank M Y≤zRank M M.E := zRank_mono M (hg.symm ▸ subset_univ _)
    rw [free_zRank_formula M hg,free_zCard_formula]
    by_cases hx : Fin.last n∈X
    · rw [ite_eq_left hx]
      change zCard Y+1+1≤2*min (zRank M M.E) (zRank M Y+1)
      by_cases hy : Y.Nonempty
      · have hy' := (diagonalDilworth_indep M hn I).mp HI |>.2 _ hY hy
        change zRank D M.E < 2*zRank M M.E-1 at hD
        by_cases H : zRank M Y+1≤zRank M M.E
        · rw [min_eq_right H]; omega
        · rw [min_eq_left (le_of_not_ge H)]; omega
      · rw [not_nonempty_iff_eq_empty.mp hy]
        simp only [zCard,zRank,encard_empty,ENat.toNat_zero,Int.natCast_zero,eRk_empty,zero_add]
        have hr' : (1:ℤ) ≤ (M.eRk M.E).toNat := by simpa [zRank] using (show (1:ℤ)≤zRank M M.E by omega)
        rw [min_eq_right hr']
        norm_num
    · rw [ite_eq_right hx,add_zero,add_zero,min_eq_right rY]
      have hYne : Y.Nonempty := by
        obtain ⟨x,hxX⟩ := hXne
        have hxB := (mem_insert_iff.mp (hX hxX)).resolve_left (fun eq=>hx (eq ▸ hxX))
        rw [E] at hxB
        obtain ⟨i,_,rfl⟩ := hxB
        exact ⟨i,hxX⟩
      exact (diagonalDilworth_indep M hn I).mp HI |>.2 _ hY hYne
  have b := hB.eq_of_subset_indep K (subset_insert _ _)
  exact hb (b.symm ▸ mem_insert _ _)

theorem rankTop_free_requires_expected_dilworth {n : ℕ} (M : Matroid (Fin (n+1))) (hg : M.E=univ)
    (hn : ∀ i∈M.E,M.IsNonloop i) (hp : rankTop (addFreePoint M) ≠ 0) :
    zRank (diagonalDilworth M hn) M.E = 2*zRank M M.E-1 := by
  let N := addFreePoint M
  have g : N.E=univ := addFreePoint_ground M hg
  have hC : CircuitConnected N := addFreePoint_connected hg (fun i=>hn i (hg ▸ mem_univ i))
  have he : N.E.Nonempty := g ▸ univ_nonempty
  have hclean : cleanGround N := by
    by_contra hc
    apply hp
    change rankTop N=0
    simp [rankTop,actualG,he.ne_empty,hc]
  have le := diagonal_rank_le_part M hn M.E Subset.rfl (hg ▸ univ_nonempty)
  apply le_antisymm le
  by_contra! h
  have H := zRank_mono M (singleton_subset_iff.mpr (hg ▸ mem_univ (0 : Fin (n+1))))
  have H' : zRank M ({0} : Set (Fin (n+1)))=1 := by simp [zRank,(hn 0 (hg ▸ mem_univ 0)).eRk_eq]
  rw [H'] at H
  let hn' (i : Fin (n+2)) (hi : i∈N.E) := (hclean i hi).1
  have hcol := freeDilworth_mark_coloop_if_deficient M hg hn hn' (by omega) h
  exact hp (rankTop_zero_of_diagonal_coloop_fin N g hC hclean hn' hcol)


#print axioms freeDilworth_mark_coloop_if_deficient
#print axioms rankTop_free_requires_expected_dilworth
end KiwiLean.Speyer.Structure.Cells
