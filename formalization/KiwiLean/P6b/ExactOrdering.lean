import KiwiLean.P6b.ExactDirections

/-! Obtain an actual enumeration of all colors, with every nonadjacent
pair of levels completely joined in the indicated direction. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [PartialOrder V] [Fintype I] {k : ℕ}

theorem order_missing (c : V → I) (hk : Fintype.card I = k)
    (hi : internalCount (compGraph V) c = 0)
    (hs : ∀ i, 2*missingCount (compGraph V) c < sizes c i) :
    ∃ r : I ≃ Fin k, (∀ x y, x < y → r (c x) < r (c y)) ∧
      ∀ x y, (r (c x)).val+1 < (r (c y)).val → x < y := by
  let A (i : I) := univ.filter (fun j ↦ Before c j i)
  have hc (i) : (A i).card < k := by
    rw [← hk,← card_univ]
    refine card_lt_card ⟨subset_univ _,?_⟩
    exact fun h ↦ (Before.ne (mem_filter.mp (h (mem_univ i))).2 hi) rfl
  let f (i : I) : Fin k := ⟨(A i).card,hc i⟩
  have hm {i j} (h : Before c i j) : f i < f j := by
    apply Fin.lt_def.mpr
    change (A i).card < (A j).card
    refine card_lt_card ⟨?_,?_⟩
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,Before.trans (mem_filter.mp hz).2 h hi hs⟩
    · intro hh
      exact Before.ne (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,h⟩))).2 hi rfl
  have hinj : Function.Injective f := by
    intro i j hh
    by_contra hn
    rcases before_total hn hs with h|h
    · exact (hm h).ne hh
    · exact (hm h).ne hh.symm
  let r : I ≃ Fin k := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hk.trans (Fintype.card_fin _).symm⟩)
  have hback {i j} (h : r i < r j) : Before c i j := by
    have hn : i ≠ j := fun he ↦ h.ne (congrArg r he)
    exact (before_total hn hs).resolve_right (fun h' ↦ h.not_ge (hm h').le)
  refine ⟨r,fun x y h ↦ hm ⟨x,y,rfl,rfl,h⟩,?_⟩
  intro x y h
  let m : Fin k := ⟨(r (c x)).val + 1,h.trans (r (c y)).isLt⟩
  obtain ⟨i,he⟩ := r.surjective m
  have h₁ : r (c x) < r i := by rw [he]; exact Fin.lt_def.mpr (Nat.lt_succ_self _)
  have h₂ : r i < r (c y) := by rw [he]; exact Fin.lt_def.mpr h
  exact through_color (hback h₁) (hback h₂) hi hs

theorem Fits.order_missing {p α ε : ℝ} {K : ℕ} {c : V → I} (hc : Fits p (compGraph V) c α K ε)
    (hk : Fintype.card I = k) (hi : internalCount (compGraph V) c = 0) :
    ∃ r : I ≃ Fin k, (∀ x y, x < y → r (c x) < r (c y)) ∧
      ∀ x y, (r (c x)).val+1 < (r (c y)).val → x < y :=
  Exact.order_missing c hk hi fun i ↦ by
    have hh := hc.roomy i
    omega

#print axioms order_missing
#print axioms Fits.order_missing
end
end KiwiLean.P6b.Exact
