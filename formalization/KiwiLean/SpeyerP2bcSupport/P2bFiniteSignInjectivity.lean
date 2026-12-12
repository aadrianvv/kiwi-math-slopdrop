module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignFibers

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped BigOperators Classical
variable {E : Type*} [DecidableEq E]

theorem fiberCount_insert_absent (F : Finset E → Finset E → Prop)
    (J S : Finset E) {e : E} (he : e ∉ S) :
    fiberCount F (insert e J) S = fiberCount F J S := by
  have K : S ∩ insert e J = S ∩ J := by
    ext x; by_cases hx : x=e
    · subst x; simp [he]
    · simp [hx]
  have C : S \ insert e J = S \ J := by
    ext x; by_cases hx : x=e
    · subst x; simp [he]
    · simp [hx]
  simp only [fiberCount,liveFiber,K,C]
  congr 1
  ext T
  by_cases h : ∀ C ∈ (S ∩ J).powerset, F S (T ∪ C) <;> simp

/-- The two endpoint identities force all the intermediate fiber counts to
equal the reference transform. No hypothesis on shellability is involved. -/
theorem fiberCount_eq_signIdeal (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (c : Finset E → ℤ)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, c T)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = c S) :
    ∀ S J, fiberCount F J S = signIdeal c J S := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    let D (J : Finset E) := fiberCount F J S - signIdeal c J S
    have step (J : Finset E) (e : E) : D J ≤ D (insert e J) := by
      by_cases hj : e ∈ J
      · rw [Finset.insert_eq_of_mem hj]
      · by_cases he : e ∈ S
        · dsimp [D]
          rw [fiberCount_insert F hF J S he hj, signIdeal_insert c J S hj,
            ite_eq_left he, ih _ (Finset.erase_ssubset he) J]
          linarith [fiberKernel_nonneg F J S e]
        · dsimp [D]
          rw [fiberCount_insert_absent F J S he,signIdeal_insert c J S hj,ite_eq_right he, sub_zero]
    have ext (J U : Finset E) : D J ≤ D (U ∪ J) := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert e U he h =>
        rw [Finset.insert_union]
        exact h.trans (step _ _)
    have hzero : D ∅ = 0 := by
      dsimp [D]; rw [h₀,signIdeal_empty,sub_self]
    intro J
    have hlo := ext ∅ J
    rw [Finset.union_empty,hzero] at hlo
    have hhi := ext J S
    have complete : D (S ∪ J) = 0 := by
      dsimp [D]
      rw [h₁ S _ Finset.subset_union_left,signIdeal_final c Finset.subset_union_left,sub_self]
    rw [complete] at hhi
    exact sub_eq_zero.mp (le_antisymm hhi hlo)

theorem no_double_killed_fiber
    (F : Finset E → Finset E → Prop)
    (hF : ∀ S T e, F S T → F (S.erase e) (T.erase e))
    (c : Finset E → ℤ)
    (h₀ : ∀ S, fiberCount F ∅ S = ∑ T ∈ S.powerset, c T)
    (h₁ : ∀ S J, S ⊆ J → fiberCount F J S = c S)
    {J S T : Finset E} {e : E} (he : e ∈ S) (hj : e ∉ J)
    (hT : T ⊆ S \ insert e J) (h : liveFiber F J (S.erase e) T) :
    liveFiber F J S T ∨ liveFiber F J S (insert e T) := by
  have hEq := fiberCount_eq_signIdeal F hF c h₀ h₁
  have K := fiberCount_insert F hF J S he hj
  rw [hEq,hEq,hEq,signIdeal_insert c J S hj,ite_eq_left he] at K
  have hz : fiberKernel F J S e = 0 := by linarith
  by_contra hn
  push Not at hn
  let g (U : Finset E) : ℤ :=
    if liveFiber F J (S.erase e) U ∧ ¬liveFiber F J S U ∧ ¬liveFiber F J S (insert e U)
    then 1 else 0
  have hle := Finset.single_le_sum (f:=g)
    (fun U _ => by dsimp [g]; split <;> omega) (Finset.mem_powerset.mpr hT)
  have hg : g T = 1 := ite_eq_left ⟨h,hn.1,hn.2⟩
  change g T ≤ fiberKernel F J S e at hle
  omega

#print axioms fiberCount_eq_signIdeal
#print axioms no_double_killed_fiber
end KiwiLean.Speyer.Structure.Cells
