module

public import KiwiLean.SpeyerP2bcSupport.FreeFlags

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical
variable {n : ℕ}

theorem prefixRankNat_mono (M : Matroid (Fin n)) (s : FinOrder n) :
    Monotone (prefixRankNat M s) := by
  intro i j h
  exact ENat.toNat_le_toNat (M.eRk_mono (fun _ hx => lt_of_lt_of_le hx h))
    (finite_eRk _ _)

theorem prefixRankNat_at_size (M : Matroid (Fin n)) (hM : M.E=univ) (s : FinOrder n) :
    prefixRankNat M s n = M.eRank.toNat := by
  have E : orderPrefixSet s n = M.E := by
    rw [hM]
    ext i
    exact iff_of_true (s.symm i).isLt (mem_univ _)
  rw [prefixRankNat,E,eRk_ground]

/-- The rank-completion pivot is the last selected old slot. The certificate
specifies the exact initial segment of the rank growth. -/
theorem prefix_rank_completion_pivot (M : Matroid (Fin n)) (hM : M.E=univ)
    (s : FinOrder n) (hr : 0 < M.eRank.toNat) :
    ∃ b : Fin n,
      orderBasisFlag M s b = true ∧
      (∀ k : ℕ, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ b.val) := by
  have exists_span : ∃ k, prefixRankNat M s k = M.eRank.toNat :=
    ⟨n,prefixRankNat_at_size M hM s⟩
  let c := Nat.find exists_span
  have hc : prefixRankNat M s c = M.eRank.toNat := Nat.find_spec exists_span
  have bound : c ≤ n := Nat.find_min' exists_span (prefixRankNat_at_size M hM s)
  have hcpos : c ≠ 0 := by
    intro h
    rw [h,prefixRankNat,show orderPrefixSet s 0 = ∅ by ext i; simp [orderPrefixSet],eRk_empty] at hc
    exact hr.ne' hc.symm
  let b : Fin n := ⟨c-1,by omega⟩
  have Hb : ∀ k, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ b.val := by
    intro k
    constructor
    · intro h
      by_contra! hn
      have H : c≤k := by change c-1<k at hn; omega
      exact h.not_ge (hc ▸ prefixRankNat_mono M s H)
    · intro h
      have H : k<c := by change k ≤ c-1 at h; omega
      exact lt_of_le_of_ne (prefixRankNat_le M s k) (Nat.find_min exists_span H)
  refine ⟨b,?_,Hb⟩
  rw [flag_prefix_strict]
  have E : b.val+1=c := by change c-1+1=c; omega
  rw [E,hc]
  exact (Hb b.val).mpr le_rfl

theorem addFreePoint_old_flag_pivot_characterization (M : Matroid (Fin n)) (hM : M.E=univ)
    (s : FinOrder n) (p : Fin (n+1)) (b : Fin n)
    (H : ∀ k, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ b.val) (i : Fin n) :
    orderBasisFlag (addFreePoint M) (insertFreeOrder s p) (p.succAbove i) = true ↔
      orderBasisFlag M s i = true ∧ ¬(i=b ∧ p.val ≤ b.val) := by
  rw [addFreePoint_flag_old M hM,H]
  by_cases hb : i=b
  · subst i
    simp
  · have hh := fun h : orderBasisFlag M s i=true => (flag_prefix_strict M s i).mp h
    constructor
    · rintro ⟨h,_⟩
      exact ⟨h,by simp [hb]⟩
    · rintro ⟨h,_⟩
      have Hi : i.val ≤ b.val :=
        (H _).mp ((hh h).trans_le (prefixRankNat_le M s (i.val+1)))
      have Hlt : i.val < b.val := lt_of_le_of_ne Hi (fun h => hb (Fin.ext h))
      exact ⟨h,Or.inr (by omega)⟩

#print axioms prefix_rank_completion_pivot
#print axioms addFreePoint_old_flag_pivot_characterization
end KiwiLean.Speyer.Structure.Cells
