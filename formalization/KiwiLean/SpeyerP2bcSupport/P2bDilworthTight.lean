module

public import KiwiLean.SpeyerP2bcSupport.BasePacking

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

/-- Diagonal Dilworth independence on a fixed loopless ground. -/
def diagonalDilworthIndep (M : Matroid E) (I : Set E) : Prop :=
  I⊆M.E ∧ ∀ X⊆I, X.Nonempty → zCard X+1≤2*zRank M X

def diagonalDilworthTight (M : Matroid E) (I X : Set E) : Prop :=
  X⊆I ∧ X.Nonempty ∧ zCard X+1=2*zRank M X

omit [Finite E] in
theorem diagonalDilworthIndep_subset {M : Matroid E} {I J : Set E}
    (hi : diagonalDilworthIndep M I) (h : J⊆I) : diagonalDilworthIndep M J :=
  ⟨h.trans hi.1,fun X hx=>hi.2 X (hx.trans h)⟩

theorem diagonalDilworthTight_union {M : Matroid E} {I A B : Set E}
    (hI : diagonalDilworthIndep M I) (hA : diagonalDilworthTight M I A)
    (hB : diagonalDilworthTight M I B) (hN : (A∩B).Nonempty) :
    diagonalDilworthTight M I (A∪B) := by
  have H := hI.2 (A∩B) (inter_subset_left.trans hA.1) hN
  have U := hI.2 (A∪B) (union_subset hA.1 hB.1) (hA.2.1.mono subset_union_left)
  have hc : zCard A+zCard B=zCard (A∩B)+zCard (A∪B) := by
    have H := Set.ncard_union_add_ncard_inter A B
    unfold zCard
    change ((A.ncard:ℕ):ℤ)+B.ncard=((A∩B).ncard:ℕ)+(A∪B).ncard
    omega
  have hsub := zRank_submod M A B
  have ha := hA.2.2
  have hb := hB.2.2
  exact ⟨union_subset hA.1 hB.1,hA.2.1.mono subset_union_left,by omega⟩

theorem diagonalDilworth_blocking_tight {M : Matroid E} {I : Set E} {e : E}
    (hI : diagonalDilworthIndep M I) (he : e ∈ M.E) (hNL : M.IsNonloop e)
    (hf : ¬diagonalDilworthIndep M (insert e I)) :
    ∃ S, diagonalDilworthTight M I S ∧ e∈M.closure S := by
  have hG := insert_subset he hI.1
  unfold diagonalDilworthIndep at hf
  push Not at hf
  obtain ⟨X,hX,hXn,hfail⟩ := hf hG
  have hxe : e∈X := by
    by_contra hn
    have hs : X⊆I := by
      intro i hi'
      rcases mem_insert_iff.mp (hX hi') with h|h
      · exact (hn (h ▸ hi')).elim
      · exact h
    exact (not_le_of_gt hfail) (hI.2 X hs hXn)
  let S := X\{e}
  have hSX : S⊆X := sdiff_subset
  have hSI : S⊆I := by
    intro i hi'
    exact (mem_insert_iff.mp (hX hi'.1)).resolve_left (fun H=>hi'.2 H)
  have hE : insert e S=X := by dsimp [S]; rw [insert_sdiff_singleton,insert_eq_of_mem hxe]
  have hSn : S.Nonempty := by
    by_contra hn
    have hempty := not_nonempty_iff_eq_empty.mp hn
    have J : X={e} := by rw [←hE,hempty]; simp
    rw [J] at hfail
    have hr : zRank M ({e}:Set E)=1 := by rw [zRank,hNL.eRk_eq]; rfl
    simp [zCard,hr] at hfail
  have hS0 := hI.2 S hSI hSn
  have hS1 := zRank_mono M hSX
  have hcard : zCard X=zCard S+1 := by
    calc
      zCard X = zCard (insert e S) := by rw [hE]
      _ = _ := zCard_insert (by simp [S])
  have ht : zCard S+1=2*zRank M S := by omega
  have hR : zRank M X=zRank M S := by omega
  refine ⟨S,⟨hSI,hSn,ht⟩,?_⟩
  by_contra hn
  have hec : e ∈ M.E\M.closure S := ⟨he,hn⟩
  have inc := M.eRk_insert_eq_add_one hec
  rw [hE] at inc
  have Hx := ENat.natCast_toNat (finite_eRk M X)
  have Hs := ENat.natCast_toNat (finite_eRk M S)
  have E : (M.eRk X).toNat=(M.eRk S).toNat := by unfold zRank at hR; omega
  rw [←Hx,←Hs,E,←Nat.cast_one,←Nat.cast_add] at inc
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (ENat.natCast_inj.mp inc)

#print axioms diagonalDilworthTight_union
#print axioms diagonalDilworth_blocking_tight
end KiwiLean.Speyer.Structure.Penultimate
