import KiwiLean.R552.QuadraticReserve

/-! Literal diagonal and touching-edge bounds for the tested toggle field. -/
set_option autoImplicit false
-- The same branch simplifier is used for both truth values.
set_option linter.unusedSimpArgs false
noncomputable section
namespace KiwiLean.R552
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def testedToggle (A : Finset V) (x : ℝ) (u v : V) (M : Finset (Sym2 V)) : ℝ :=
  centeredToggle x u v M * freeTest A M

private lemma notVacant_of_selected {u v a b : V} {M : Finset (Sym2 V)}
    (he : s(u,v) ∈ M) (hc : ∃ z, z ∈ s(u,v) ∧ z ∈ s(a,b)) :
    ¬(a ∈ free M ∧ b ∈ free M) := by
  rintro ⟨ha,hb⟩
  obtain ⟨z,hze,hzf⟩ := hc
  by_cases hz : z = a
  · subst z
    exact (mem_free.mp ha _ he hze)
  · have hh : z = b := (Sym2.mem_iff.mp hzf).resolve_left hz
    subst z
    exact (mem_free.mp hb _ he hze)

omit [Fintype V] [DecidableEq V] in
private lemma own_incident (u v : V) : ∃ z, z ∈ s(u,v) ∧ z ∈ s(u,v) :=
  ⟨u,Sym2.mem_iff.mpr (Or.inl rfl),Sym2.mem_iff.mpr (Or.inl rfl)⟩

theorem gibbsMean_testedToggle_diagonal {u v : V} (he : G.Adj u v) (x : ℝ)
    (A : Finset V) (hA : Disjoint A s(u,v).toFinset) :
    gibbsMean G x (fun M => testedToggle A x u v M * testedToggle A x u v M) =
      (x+x^2)*freeProbability G x (insert u (insert v A)) := by
  have H := gibbsMean_congr G x
    (f := fun M => testedToggle A x u v M * testedToggle A x u v M)
    (g := fun M => selectedFlag s(u,v) M * freeTest A M +
       x^2 * freeTest (insert u (insert v A)) M)
    (fun M => by
      unfold testedToggle centeredToggle selectedFlag vacantPairFlag freeTest
      simp only [insert_subset_iff]
      by_cases hs : s(u,v) ∈ M.1
      · have hv := notVacant_of_selected hs (own_incident u v)
        by_cases ha : A ⊆ free M.1 <;> simp [-mem_free,hs,hv,ha]
      · by_cases hf : u ∈ free M.1 ∧ v ∈ free M.1
        · rcases hf with ⟨hu,hv⟩
          by_cases ha : A ⊆ free M.1 <;> simp [-mem_free,hs,hu,hv,ha,pow_two]
        · by_cases ha : A ⊆ free M.1 <;> simp [-mem_free,hs,hf,ha,←and_assoc])
  rw [H,gibbsMean_add,gibbsMean_const_mul,gibbsMean_selected_reserve G he x A hA]
  change x * freeProbability G x _ + x^2 * freeProbability G x _ = _
  ring

theorem gibbsMean_testedToggle_separate {u v a b : V} (he : G.Adj u v) (x : ℝ)
    (A : Finset V) (hA : Disjoint A s(u,v).toFinset)
    (hne : s(u,v) ≠ s(a,b))
    (hf : Disjoint ({a,b} : Finset V) s(u,v).toFinset) :
    gibbsMean G x (fun M => testedToggle A x u v M * testedToggle A x a b M) = 0 := by
  have H := gibbsMean_congr G x
    (f := fun M => testedToggle A x u v M * testedToggle A x a b M)
    (g := fun M => centeredToggle x u v M * (centeredToggle x a b M * freeTest A M))
    (fun M => by unfold testedToggle freeTest; split <;> ring)
  rw [H,gibbsMean_disjoint_toggle_moment G he x A hA hne hf]

theorem gibbsMean_testedToggle_touching {u v a b : V} (x : ℝ)
    (A : Finset V) (hne : s(u,v) ≠ s(a,b))
    (hc : ∃ z, z ∈ s(u,v) ∧ z ∈ s(a,b)) :
    gibbsMean G x (fun M => testedToggle A x u v M * testedToggle A x a b M) =
      x^2 * freeProbability G x (insert u (insert v (insert a (insert b A)))) := by
  have H := gibbsMean_congr G x
    (f := fun M => testedToggle A x u v M * testedToggle A x a b M)
    (g := fun M => x^2*freeTest (insert u (insert v (insert a (insert b A)))) M)
    (fun M => by
      have hc' : ∃ z, z ∈ s(a,b) ∧ z ∈ s(u,v) := by
        obtain ⟨z,hze,hzf⟩ := hc
        exact ⟨z,hzf,hze⟩
      unfold testedToggle centeredToggle selectedFlag vacantPairFlag freeTest
      simp only [insert_subset_iff]
      by_cases he : s(u,v) ∈ M.1
      · have hf : s(a,b) ∉ M.1 := by
          intro h
          obtain ⟨z,hze,hzf⟩ := hc
          exact hne (M.2.eq_of_incident he h hze hzf)
        have hv := notVacant_of_selected he (own_incident u v)
        have hb := notVacant_of_selected he hc
        by_cases ha : A ⊆ free M.1 <;> simp [-mem_free,he,hf,hv,hb,ha,←and_assoc]
      · by_cases hf : s(a,b) ∈ M.1
        · have hv := notVacant_of_selected hf hc'
          have hb := notVacant_of_selected hf (own_incident a b)
          by_cases ha : A ⊆ free M.1 <;> simp [-mem_free,he,hf,hv,hb,ha,←and_assoc]
        · by_cases hv : u ∈ free M.1 ∧ v ∈ free M.1
          · rcases hv with ⟨hu,hv⟩
            by_cases hf' : a ∈ free M.1 ∧ b ∈ free M.1
            · rcases hf' with ⟨ha,hb⟩
              by_cases hA : A ⊆ free M.1 <;> simp [-mem_free,he,hf,hu,hv,ha,hb,hA,pow_two]
            · by_cases hA : A ⊆ free M.1 <;> simp [-mem_free,he,hf,hu,hv,hf',hA,←and_assoc]
          · by_cases hA : A ⊆ free M.1 <;> simp [-mem_free,he,hf,hv,hA,←and_assoc])
  rw [H,gibbsMean_const_mul,freeProbability]

#print axioms gibbsMean_testedToggle_diagonal
#print axioms gibbsMean_testedToggle_touching
end KiwiLean.R552
