module

public import KiwiLean.SpeyerP2bcSupport.P2bCrowdTop
public import KiwiLean.SpeyerP2bcSupport.LocalPrefixActual
public import KiwiLean.SpeyerP2bcSupport.ActualDegree

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

theorem rankTop_nonzero_corank_at_least_rank {E : Type*} [Finite E] (M : Matroid E)
    (hp : rankTop M ≠ 0) : M.eRank.toNat ≤ M✶.eRank.toNat := by
  by_contra! h
  exact hp (actualG_coeff_zero_above_corank M h)

theorem free_top_crowding {n : ℕ} (M : Matroid (Fin (n+1))) (hg : M.E=univ)
    (hn : ∀ i, M.IsNonloop i) (hp : rankTop (addFreePoint M) ≠ 0) (X : Set (Fin (n+1))) :
    ((X.ncard:ℤ)-2*zRank M X ≤ (M.E.ncard:ℤ)+1-2*zRank M M.E) ∧
    (X.Nonempty → (X.ncard:ℤ)-2*zRank M X < (M.E.ncard:ℤ)+1-2*zRank M M.E) := by
  let N := addFreePoint M
  have hh : N.E=univ := addFreePoint_ground M hg
  have hr : N.eRank=M.eRank := addFreePoint_rank_eq M hg
  have hcard : N.E.ncard=M.E.ncard+1 := by rw [hh,hg]; simp
  have eN : (N.E.ncard:ℤ) = (M.E.ncard:ℤ)+1 := by exact_mod_cast hcard
  have hrz : zRank N N.E=zRank M M.E := by simp [zRank,hr]
  have cor := rankTop_nonzero_corank_at_least_rank N hp
  have card := rank_corank_card_finite N
  have ub : 0 ≤ (M.E.ncard:ℤ)+1-2*zRank M M.E := by
    rw [←eN,←hrz]
    simp only [zRank,eRk_ground]
    omega
  by_cases hx : X.Nonempty
  · let Y := Fin.castSucc '' X
    have HY : Y ⊂ N.E := by
      refine (show Y⊆N.E by rw [hh]; exact subset_univ Y).ssubset_of_ne ?_
      intro eq
      have h : Fin.last (n+1) ∈ Y := by rw [eq,hh]; trivial
      obtain ⟨j,_,hj⟩ := h
      have H := congrArg Fin.val hj
      change j.val=n+1 at H
      have := j.isLt
      omega
    have hnY : Y.Nonempty := hx.image Fin.castSucc
    have hcardX : Y.ncard = X.ncard := ncard_image_of_injective X (Fin.castSucc_injective _)
    have hm : CircuitConnected N := addFreePoint_connected hg hn
    have hYrank : zRank N Y = zRank M X := by
      have no : Fin.last (n+1) ∉ Y := by
        intro h
        obtain ⟨j,_,hj⟩ := h
        have H := congrArg Fin.val hj
        change j.val=n+1 at H
        have := j.isLt
        omega
      have H := M.eRk_le_eRank X
      unfold zRank N
      rw [addFreePoint_eRk M hg,ite_eq_right no,add_zero,(Fin.castSucc_injective _).preimage_image]
      rw [ENat.natCast_toNat (by rw [←eRk_ground]; exact finite_eRk _ _),min_eq_right H]
    have H : ¬((N.E.ncard:ℤ)-2*zRank N N.E ≤ (Y.ncard:ℤ)-2*zRank N Y) :=
      fun H => hp (rankTop_zero_of_crowded_proper N hm Y HY hnY H)
    rw [eN,hrz,hcardX,hYrank] at H
    exact ⟨(lt_of_not_ge H).le,fun _=>lt_of_not_ge H⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hx]
    exact ⟨by simpa [zRank] using ub,fun h => False.elim (Set.not_nonempty_empty h)⟩

#print axioms free_top_crowding
end KiwiLean.Speyer.Structure.Cells
