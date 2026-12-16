import KiwiLean.R552.QuadraticToggle

/-! Local centered insertion while retaining a fixed set of vacant vertices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem freeTest_insert_disjoint (A : Finset V) (M : Finset (Sym2 V)) (e : Sym2 V)
    (hA : Disjoint A e.toFinset) : freeTest A (insert e M) = freeTest A M := by
  unfold freeTest
  rw [free_insert]
  have h : (A ⊆ free M \ e.toFinset) ↔ A ⊆ free M := by
    constructor
    · exact fun H => H.trans sdiff_subset
    · intro H i hi
      exact mem_sdiff.mpr ⟨H hi,fun he => (disjoint_left.mp hA hi he).elim⟩
  simp [h]

omit [Fintype V] in
theorem selectedFlag_insert_of_ne (M : Finset (Sym2 V)) {e f : Sym2 V} (hne : e ≠ f) :
    selectedFlag e (insert f M) = selectedFlag e M := by
  simp [selectedFlag,hne]

theorem centeredToggle_insert_disjoint {u v : V} (M : Finset (Sym2 V)) (x : ℝ)
    {e : Sym2 V} (he : e ≠ s(u,v)) (h : Disjoint ({u,v} : Finset V) e.toFinset) :
    centeredToggle x u v (insert e M) = centeredToggle x u v M := by
  unfold centeredToggle
  rw [selectedFlag_insert_of_ne M he.symm]
  have H (N : Finset (Sym2 V)) : vacantPairFlag u v N = freeTest {u,v} N := by
    simp [vacantPairFlag,freeTest,insert_subset_iff]
  rw [H,H,freeTest_insert_disjoint _ _ _ h]

theorem gibbsMean_disjoint_toggle_moment {u v a b : V} (he : G.Adj u v) (x : ℝ)
    (A : Finset V) (hA : Disjoint A s(u,v).toFinset)
    (hne : s(u,v) ≠ s(a,b))
    (hf : Disjoint ({a,b} : Finset V) s(u,v).toFinset) :
    gibbsMean G x (fun M => centeredToggle x u v M *
      (centeredToggle x a b M * freeTest A M)) = 0 := by
  apply gibbsMean_toggle_centered G he x
  intro M _ _
  rw [centeredToggle_insert_disjoint M.1 x hne hf,
    freeTest_insert_disjoint A M.1 _ hA]

theorem gibbsMean_selected_reserve {u v : V} (he : G.Adj u v) (x : ℝ)
    (A : Finset V) (hA : Disjoint A s(u,v).toFinset) :
    gibbsMean G x (fun M => selectedFlag s(u,v) M * freeTest A M) =
      x * freeProbability G x (insert u (insert v A)) := by
  have E := gibbsMean_congr G x
    (f := fun M => selectedFlag s(u,v) M * freeTest A M)
    (g := fun M => if s(u,v) ∈ M then freeTest A M else 0)
    (fun M => by unfold selectedFlag; split <;> simp)
  rw [E,gibbsMean_insert G he x (freeTest A),freeProbability]
  congr 1
  apply gibbsMean_congr
  intro M
  rw [freeTest_insert_disjoint A M.1 _ hA]
  simp only [freeTest, insert_subset_iff]
  split_ifs <;> simp_all

#print axioms gibbsMean_disjoint_toggle_moment
#print axioms gibbsMean_selected_reserve

end KiwiLean.R552
