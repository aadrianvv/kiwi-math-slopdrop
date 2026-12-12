import DistinguishingRatioBox

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Among finite rays active on the fixed axis, choose a maximal normalized
vector. Distinct tuples then each fall strictly below it in some coordinate. -/
theorem finite_max_normalized_direction {ι σ : Type*} [Fintype σ]
    (I : Finset ι) (hI : I.Nonempty) (V : ι → σ → ℕ) (r : σ)
    (hinj : (I : Set ι).InjOn (fun v j => (V v j : ℚ)/(V v r))) :
    ∃ u ∈ I, ∀ v ∈ I, v ≠ u → ∃ j, (V v j : ℚ)/(V v r) < (V u j : ℚ)/(V u r) := by
  classical
  let R (v : ι) (j : σ) : ℚ := (V v j : ℚ)/(V v r)
  obtain ⟨u,hu,hmax⟩ := I.exists_max_image (fun v => ∑ j,R v j) hI
  refine ⟨u,hu,fun v hv hne => ?_⟩
  by_contra! h
  have H (j : σ) : R u j ≤ R v j := h j
  have HH : R v ≠ R u := fun h => hne (hinj hv hu h)
  obtain ⟨j,hj⟩ : ∃ j, R v j ≠ R u j := by
    by_contra! h
    exact HH (funext h)
  have he : (∑ i,R u i) < ∑ i,R v i :=
    Finset.sum_lt_sum (fun i _ => H i)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (H j) hj.symm⟩
  exact (not_lt_of_ge (hmax v hv)) he

/-- A ray meeting every positive constraint has a unique largest cutoff
among strictly separated ratios. The controlling coordinate of a rival
cannot be the fixed axis when a witness outranks it. -/
theorem exists_controller_of_ratios {σ : Type*} [Fintype σ]
    (v : σ → ℕ) (q : σ → ℚ) (r : σ) (hqr : q r = 1)
    (hV : ∀ j, 0 < q j → 0 < v j)
    (hsep : ∀ i j, 0 < q i → 0 < q j → i ≠ j →
      0 < v i → 0 < v j → q i * v j ≠ q j * v i) :
    ∃ c : σ, 0 < q c ∧ 0 < v c ∧
      (∀ j, 0 < q j → j ≠ c → q j * v c < q c * v j) ∧
      (∀ j, 0 < q j → q r * v j < q j * v r → c ≠ r) := by
  classical
  let I := Finset.univ.filter (fun i => 0 < q i)
  have hr : r ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hqr];norm_num⟩
  have hp (i : σ) (hi : i ∈ I) : 0 < q i := (Finset.mem_filter.mp hi).2
  obtain ⟨c,hc,hmax⟩ := I.exists_max_image (fun j => q j / (v j : ℚ)) ⟨r,hr⟩
  have H (j : σ) (hj : 0 < q j) : q j * v c ≤ q c * v j :=
    (div_le_div_iff₀ (by exact_mod_cast hV j hj)
      (by exact_mod_cast hV c (hp c hc))).mp
      (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
  exact ⟨c,hp c hc,hV c (hp c hc),
    fun j hj hne => lt_of_le_of_ne (H j hj) (hsep j c hj (hp c hc) hne (hV j hj) (hV c (hp c hc))),
    fun j hj hlt he => (not_lt_of_ge (he ▸ H j hj)) hlt⟩

#print axioms finite_max_normalized_direction
#print axioms exists_controller_of_ratios
end KiwiLean.P3a
