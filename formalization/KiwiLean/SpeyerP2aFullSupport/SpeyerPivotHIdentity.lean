module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotActualH

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial
variable {m n : ℕ}

noncomputable def pivotCharacter {k : ℕ} (r : Fin k) (i : Fin k) : ℝˣ :=
  (standardCharacters k r)⁻¹ * standardCharacters k i

theorem pivotCharacter_inj {k : ℕ} (r : Fin k) : Function.Injective (pivotCharacter r) :=
  fun _ _ H => standardCharacters_injective k (mul_left_cancel H)

@[simp] theorem pivotCharacter_at {k : ℕ} (r : Fin k) : pivotCharacter r r = 1 := inv_mul_cancel _

theorem chart_clean {k : ℕ} {β : Type*} [Finite β] (M : Matroid β)
    (j : Fin k → β) (hj : Function.Injective j) (hJ : range j=M.E)
    (cM : cleanGround M) : cleanGround (M.comap j) := by
  intro i _
  exact ⟨(chart_nonloop M j i).mpr (cM _ (hJ ▸ mem_range_self i)).1,
    (chart_coloop M j hj hJ i).not.mpr (cM _ (hJ ▸ mem_range_self i)).2⟩

theorem pivot_actualH_identity (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hn : M.IsNonloop p) (hnq : N.IsNonloop q)
    (hm : 1 ≤ m) (hn' : 1 ≤ n) (cM : cleanGround M) (cN : cleanGround N)
    (cS : cleanGround (gluedSeries M N hM hN p q r hp hq))
    (cP : cleanGround (gluedParallel M N hM hN p q r hn hnq))
    (cD : cleanGround ((gluedSeries M N hM hN p q r hp hq) ／ {r})) :
    let S := gluedSeries M N hM hN p q r hp hq
    let P := gluedParallel M N hM hN p q r hn hnq
    let D := S ／ {r}
    actualH S = actualH D ∧ actualH P = actualH D := by
  intro S P D
  let T := pivotCharacter r
  have ht := pivotCharacter_inj r
  have gD := glued_contraction_ground p q r M N hM hN hp hq
  have hd := chart_clean D r.succAbove Fin.succAbove_right_injective gD.symm cD
  obtain ⟨L,R⟩ := pivot_diagonal_split p q r M N hM hN hp hq hn hnq T ht (pivotCharacter_at r)
    hm hn' cM cN cS cP hd
  rw [axisBi_eq_actualH (by omega) S (gluedSeries_ground M N hM hN p q r hp hq) cS T ht,
    axisBi_eq_actualH_chart (by omega) D r.succAbove Fin.succAbove_right_injective gD.symm cD
      (T ∘ r.succAbove) (ht.comp Fin.succAbove_right_injective)] at L
  rw [axisBi_eq_actualH (by omega) P (gluedParallel_ground M N hM hN p q r hn hnq) cP T ht,
    axisBi_eq_actualH_chart (by omega) D r.succAbove Fin.succAbove_right_injective gD.symm cD
      (T ∘ r.succAbove) (ht.comp Fin.succAbove_right_injective)] at R
  exact ⟨pvToBi_injective L,pvToBi_injective R⟩

#print axioms pivot_actualH_identity
end KiwiLean.Speyer.Structure
