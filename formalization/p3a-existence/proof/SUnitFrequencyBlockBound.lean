import SUnitProvedBridge
import SUnitFinitePatternCover
import ZeroSumPartition

namespace KiwiLean.P3a
open scoped BigOperators Classical

noncomputable def smoothProjectivePatternList (m : ℕ) (S : Finset ℕ) : Finset (Fin (m+1)→ℚ) :=
  (finite_signed_smooth_projective_patterns m S).toFinset

theorem smoothProjectivePatternList_nonzero (m : ℕ) (S : Finset ℕ)
    (r : Fin (m+1)→ℚ) (hr : r∈smoothProjectivePatternList m S) (i : Fin (m+1)) :
    r i≠0 := by
  obtain ⟨u,_,_,_,rfl⟩ := (Set.Finite.mem_toFinset _).mp hr
  exact div_ne_zero (u i).ne_zero (u 0).ne_zero

theorem smooth_projective_pattern_of_minimal_word {ν : Type*} (m : ℕ) (S : Finset ℕ)
    (f : ν→ℤ) (hf₀ : ∀ i,f i≠0) (hfS : ∀ i,(f i).natAbs.primeFactors⊆S)
    (x : Fin (m+1)→ν)
    (hx : minimalZeroSum (fun i => (f (x i):ℚ)) Finset.univ) :
    ∃ r∈smoothProjectivePatternList m S,∀ i,(f (x i):ℚ)=r i*(f (x 0):ℚ) := by
  classical
  let u (i : Fin (m+1)) := integerUnit (f (x i))
  have hu (i : Fin (m+1)) : (u i:ℚ)=(f (x i):ℚ) := integerUnit_val _ (hf₀ _)
  let r := projectivizeUnit m u
  refine ⟨r,(Set.Finite.mem_toFinset _).mpr ?_,?_⟩
  · exact ⟨u,fun i => signed_smooth_integerUnit_mem S _ (hf₀ _) (hfS _),
      by simpa only [hu] using hx.2.1,fun I hI hIn => by simpa only [hu] using hx.2.2 I hI hIn,rfl⟩
  · intro i
    change (f (x i):ℚ)=((u i:ℚ)/(u 0:ℚ))*(f (x 0):ℚ)
    rw [hu,hu,div_mul_cancel₀ _ (by exact_mod_cast hf₀ (x 0))]

theorem smooth_frequency_block_mass_bound {ν : Type*} [Fintype ν]
    (k : ℕ) (S : Finset ℕ) (f : ν→ℤ) (hf : Function.Injective f)
    (hf₀ : ∀ i,f i≠0) (hfS : ∀ i,(f i).natAbs.primeFactors⊆S)
    (a : ν→ℝ) (ha : ∀ i,0≤a i) (δ : ℝ) (hδ : 0≤δ) (hA : ∀ i,a i≤δ) :
    (∑ x∈Finset.univ.filter (fun x : Fin (k+2)→ν =>
        minimalZeroSum (fun i => (f (x i):ℚ)) Finset.univ),∏ i,a (x i))
      ≤ (smoothProjectivePatternList (k+1) S).card*(δ^k*∑ n,(a n)^2) := by
  classical
  apply finite_projective_patterns_total_bound k (fun i => (f i:ℚ))
    (fun x y he => hf (by change (f x:ℚ)=(f y:ℚ) at he; exact_mod_cast he)) (smoothProjectivePatternList (k+1) S)
    (smoothProjectivePatternList_nonzero _ _)
  · intro x hx
    exact smooth_projective_pattern_of_minimal_word (k+1) S f hf₀ hfS x (Finset.mem_filter.mp hx).2
  · exact ha
  · exact hδ
  · exact hA

#print axioms smooth_frequency_block_mass_bound
end KiwiLean.P3a
