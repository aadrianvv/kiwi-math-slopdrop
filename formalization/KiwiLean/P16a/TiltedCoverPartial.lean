module

import all KiwiLean.P16a.ReservoirCover
public import KiwiLean.P16a.TiltedCoverBasic

/-! Covering a fixed fraction requires only order 1/q independent-selection
reservoirs. Track the number of unrepresented indices after every step. -/

@[expose] public section
namespace KiwiLean.P16a.Tilted
open Filter Real Finset

variable {ι : Type*} {V : Finset ℕ} {p : ℕ → ℝ} {M : ℕ} {q : ℝ}
    {E : Finset ι} {P : ι → Finset ℕ}

private theorem remaining (hp : ∀ z ∈ V, p z ∈ Set.Icc (0:ℝ) 1)
    (hm : ∑ z ∈ V, p z ≤ M) (hu : ∀ i ∈ E, P i ⊆ V)
    (hs : ∀ i ∈ E, (P i).card ≤ M) (hl : ∀ i ∈ E, q ≤ ∏ z ∈ P i, p z)
    (k : ℕ) :
    ∃ R ⊆ E, (R.card:ℝ) ≤ E.card * exp (-(k*q/2)) ∧
      ∃ T : Fin k → Finset ℕ, (∀ j, (T j).card ≤ 4*M) ∧
      ∀ i ∈ E, i ∉ R → ∃ j, P i ⊆ T j := by
  induction k generalizing E with
  | zero =>
    exact ⟨E,Subset.rfl,by simp,fun _ => ∅,by simp,fun i hi h => (h hi).elim⟩
  | succ k ih =>
    obtain ⟨S,hS,hrem⟩ := Reservoir.step hp hm hu hs hl
    let F := E.filter fun i => ¬ P i ⊆ S
    have hsub : F ⊆ E := filter_subset _ _
    obtain ⟨R,hr,hc,T,ht,hcov⟩ := ih (fun i hi => hu i (hsub hi))
      (fun i hi => hs i (hsub hi)) (fun i hi => hl i (hsub hi))
    refine ⟨R,hr.trans hsub,?_,Fin.cons S T,?_,?_⟩
    · refine hc.trans ((mul_le_mul_of_nonneg_right hrem (exp_pos _).le).trans_eq ?_)
      rw [mul_assoc, ← exp_add,Nat.cast_succ]
      ring_nf
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa using hS
      · simpa using ht l
    · intro i hi h
      by_cases h' : P i ⊆ S
      · exact ⟨0,by simpa using h'⟩
      obtain ⟨l,hl⟩ := hcov i (mem_filter.mpr ⟨hi,h'⟩) h
      exact ⟨l.succ,by simpa using hl⟩

/-- After ⌈2/q⌉ steps fewer than half the indices can remain uncovered
whenever the family is nonempty. -/
theorem partial_cover (hp : ∀ z ∈ V, p z ∈ Set.Icc (0:ℝ) 1)
    (hm : ∑ z ∈ V, p z ≤ M) (hu : ∀ i ∈ E, P i ⊆ V)
    (hs : ∀ i ∈ E, (P i).card ≤ M) (hq : 0 < q) (hq' : q ≤ 1)
    (hl : ∀ i ∈ E, q ≤ ∏ z ∈ P i, p z) :
    ∃ F ⊆ E, E.card ≤ 2*F.card ∧ ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ 10/q ∧
      ∃ (c : ι → Fin k) (T : Fin k → Finset ℕ), (∀ j, (T j).card ≤ 4*M) ∧
        ∀ i ∈ F, P i ⊆ T (c i) := by
  classical
  let k := ⌈2/q⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : (k:ℝ) ≤ 10/q := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2/q)).le.trans ?_
    field_simp
    linarith
  obtain ⟨R,hr,hc,T,hT,hcov⟩ := remaining hp hm hu hs hl k
  have hhalf : 2*R.card ≤ E.card := by
    have hlow : 2 ≤ k*q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
    have he : exp (-(k*q/2)) ≤ 1/2 := by
      rw [exp_neg,one_div]
      exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (k*q/2)])
    have hu := hc.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    exact_mod_cast (show 2*(R.card:ℝ) ≤ E.card by linarith)
  have hcov' (i) (hi : i ∈ E \ R) := hcov i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  let c (i : ι) : Fin k := if hi : i ∈ E \ R then (hcov' i hi).choose else ⟨0,hk⟩
  refine ⟨E \ R, sdiff_subset, ?_, k, hk, hk', c,T,hT,?_⟩
  · have := card_sdiff_add_card_eq_card hr
    omega
  · intro i hi
    rw [show c i = _ from dite_eq_left hi]
    exact (hcov' i hi).choose_spec

end KiwiLean.P16a.Tilted
