import KiwiLean.P25a.OrderTests

/-! R407, PATCHES §2. Four points common to a carrier and a totally
indiscernible row would leave two swappable points after avoiding the
finitely many padding parameters in an adjacent order test. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I : ℚ ↪ α} {A : Set α}

private theorem spare_pads (H : RowLaws G) (row : Row G A) (I : ℚ ↪ α)
    (e : Fin 4 ↪o ℚ) (T : Set ℚ) (large : T.Infinite) (n : ℕ) :
    ∃ (c : Fin 4) (p : Fin n ↪o ℚ), (∀ j, p j ∈ T) ∧
      ∀ i, i ≠ c → ∀ j, I (p j) ∉ fibre G A (I (e i)) := by
  classical
  let U (i : Fin 4) := {t ∈ T | I t ∈ fibre G A (I (e i))}
  have ok : ∃ c : Fin 4, ∃ V : Set ℚ, V.Infinite ∧ V ⊆ T ∧
      ∀ i, i ≠ c → ∀ t ∈ V, I t ∉ fibre G A (I (e i)) := by
    by_cases h : ∃ c, (U c).Infinite
    · obtain ⟨c,hc⟩ := h
      exact ⟨c,U c,hc,fun _ ht => ht.1,fun i ne t ht bad =>
        ne (e.injective (I.injective (H.unique row bad ht.2)))⟩
    push Not at h
    exact ⟨0,T \ ⋃ i, U i,large.sdiff (Set.finite_iUnion h),Set.sdiff_subset,
      fun i _ t ht bad => ht.2 (Set.mem_iUnion.mpr ⟨i,ht.1,bad⟩)⟩
  obtain ⟨c,V,inf,sub,good⟩ := ok
  obtain ⟨W,hw,card⟩ := inf.exists_subset_card_eq n
  exact ⟨c,W.orderEmbOfFin card,fun j => sub (hw (W.orderEmbOfFin_mem card j)),
    fun i ne j => good i ne _ (hw (W.orderEmbOfFin_mem card j))⟩

private theorem two (a b : Fin 4) :
    ∃ i j : Fin 4, i < j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by
  revert a b
  decide

theorem RowLaws.excludes_four (H : RowLaws G) (row : Row G A) (seq : Carrier G I)
    (e : Fin 4 ↪o ℚ) (inside : ∀ i, I (e i) ∈ A) : False := by
  classical
  obtain ⟨n,test⟩ := seq.test
  obtain ⟨a,p,lo,left⟩ := spare_pads H row I e _ (Set.Iio_infinite (e 0)) (n+1)
  obtain ⟨b,q,hi,right⟩ := spare_pads H row I e _ (Set.Ioi_infinite (e 3)) (n+1)
  obtain ⟨i,j,ij,ia,ib,ja,jb⟩ := two a b
  let D := univ.image (I ∘ p) ∪ univ.image (I ∘ q)
  have avoid : ∀ t ∈ D, t ∉ fibre G A (I (e i)) ∧ t ∉ fibre G A (I (e j)) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact ⟨left i ia k,left j ja k⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact ⟨right i ib k,right j jb k⟩
  obtain ⟨g,fg,gi,gj⟩ := H.free row (inside i) (inside j) _ avoid
  have px (k) : p k < e i := lt_of_lt_of_le (lo k) (e.monotone (Fin.zero_le _))
  have yq (k) : e j < q k := lt_of_le_of_lt (e.monotone (show j ≤ 3 by omega)) (hi k)
  exact test p q _ _ _ _ (e.strictMono ij) (e.strictMono ij) px px yq yq g
    (fun k => fg _ (mem_union_left _ (mem_image_of_mem (I ∘ p) (mem_univ k))))
    (fun k => fg _ (mem_union_right _ (mem_image_of_mem (I ∘ q) (mem_univ k)))) gi gj

#print axioms RowLaws.excludes_four
end KiwiLean.P25a
