import KiwiLean.R552.FixedInsertions

/-!
# Weighted composition sums and the inverse insertion identity

Use the unnormalized law on block sizes of a matching. Moving a marked
edge out of one specified block produces a matching with one fewer edge
and a pair of marked vacancies in that block.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Nat
namespace KiwiLean.R552.Sparse

variable {q : ℕ}

def full (d t : ℕ) : ℝ := rect d 0 0 t

def mass (d : ℕ) (j : Fin q → ℕ) : ℝ := ∏ i, full d (j i)

def vac (d : ℕ) (j : Fin q → ℕ) (i : Fin q) : ℝ := (d : ℝ) - j i

def law (d k : ℕ) (f : (Fin q → ℕ) → ℝ) : ℝ :=
  ∑ j ∈ piAntidiag univ k, mass d j * f j

lemma mass_nonneg (d : ℕ) (j : Fin q → ℕ) : 0 ≤ mass d j :=
  prod_nonneg fun _ _ => Nat.cast_nonneg _

lemma feasible {d : ℕ} {j : Fin q → ℕ} (hj : mass d j ≠ 0) (i : Fin q) :
    0 ≤ vac d j i ∧ vac d j i ≤ d := by
  refine ⟨?_, sub_le_self _ (Nat.cast_nonneg _)⟩
  have h : j i ≤ d := by
    by_contra! h
    exact hj (prod_eq_zero (mem_univ i) (by simp [full,rect,Nat.choose_eq_zero_of_lt h]))
  exact sub_nonneg.mpr (by exact_mod_cast h)

lemma law_mono {d k : ℕ} {f g : (Fin q → ℕ) → ℝ}
    (h : ∀ j ∈ piAntidiag univ k, mass d j ≠ 0 → f j ≤ g j) : law d k f ≤ law d k g := by
  refine sum_le_sum fun j hj => ?_
  by_cases hm : mass d j = 0
  · simp [hm]
  exact mul_le_mul_of_nonneg_left (h j hj hm) (mass_nonneg _ _)

lemma law_one (q d k : ℕ) :
    law (q := q) d k (fun _ => 1) = matchingCount (blockGraph q d) k := by
  rw [← completions_zero,completions]
  simp [law,mass,full]

lemma law_relabel (d k : ℕ) (e : Fin q ≃ Fin q) (f : (Fin q → ℕ) → ℝ) :
    law d k (fun j => f (j ∘ e)) = law d k f := by
  refine sum_equiv (e.symm.arrowCongr (Equiv.refl ℕ)) ?_ ?_
  · intro j
    simp only [mem_piAntidiag,mem_univ,implies_true,and_true]
    change (∑ i, j i) = k ↔ (∑ i, j (e i)) = k
    rw [e.sum_comp j]
  · intro j _
    change mass d j * f (j ∘ e) = mass d (j ∘ e) * f (j ∘ e)
    have h : mass d (j ∘ e) = mass d j := e.prod_comp fun i => full d (j i)
    rw [h]

lemma law_identical (d k : ℕ) (a b : Fin q) (f : ℝ → ℝ) :
    law d k (fun j => f (vac d j a)) = law d k (fun j => f (vac d j b)) := by
  have h := law_relabel d k (Equiv.swap a b) (fun j => f (vac d j b))
  simpa only [vac,Function.comp_apply, Equiv.swap_apply_right] using h

/-- Ratio of consecutive matching counts in one complete bipartite block. -/
lemma mark_one (d k : ℕ) :
    full d (k+1) * (k+1 : ℝ) = full d k * ((d : ℝ) - k)^2 := by
  by_cases h : k ≤ d
  · have hh : rect d 0 0 (k+1) * (k+1) = rect d 0 0 k * (d-k)^2 := by
      simp only [rect,Nat.sub_zero,Nat.factorial_succ]
      have he := Nat.choose_succ_right_eq d k
      calc
        _ = (d.choose (k+1) * (k+1))^2 * k ! := by ring
        _ = _ := by rw [he]; ring
    rw [full,full,← Nat.cast_sub h]
    exact_mod_cast hh
  · have h0 := Nat.choose_eq_zero_of_lt (by omega : d < k)
    have h1 := Nat.choose_eq_zero_of_lt (by omega : d < k+1)
    simp [full,rect,h0,h1]

def bump (a : Fin q) : Fin q → ℕ := fun i => if i = a then 1 else 0
@[simp] lemma bump_sum (a : Fin q) : ∑ i, bump a i = 1 := by simp [bump]

lemma mass_bump (d : ℕ) (a : Fin q) (j : Fin q → ℕ) :
    mass d (j + bump a) * ((j + bump a) a : ℝ) = mass d j * vac d j a ^ 2 := by
  have he : (∏ i ∈ univ.erase a, full d ((j+bump a) i)) =
      ∏ i ∈ univ.erase a, full d (j i) := by
    exact prod_congr rfl fun i hi => by simp [bump,(mem_erase.mp hi).1]
  rw [mass, mass,← prod_erase_mul _ _ (mem_univ a),he,
    ← prod_erase_mul univ (fun i => full d (j i)) (mem_univ a)]
  simp only [Pi.add_apply, bump, ite_true,Nat.cast_add,Nat.cast_one,mul_assoc,mark_one,vac]

private lemma shift_mem {j : Fin q → ℕ} {k : ℕ} (a : Fin q) (hj : j ∈ piAntidiag univ (k+1))
    (ha : j a ≠ 0) : j ∈ (piAntidiag univ k).map (addRightEmbedding (bump a)) := by
  let t := fun i => j i - bump a i
  have ht : t + bump a = j := by
    funext i
    by_cases h : i = a
    · subst i; simp [t,bump,Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]
    · simp [t,bump,h]
  have h := (mem_piAntidiag.mp hj).1
  change (∑ i, j i) = k+1 at h
  rw [← ht] at h
  simp only [Pi.add_apply, sum_add_distrib, bump_sum, Nat.add_right_cancel_iff] at h
  exact mem_map.mpr ⟨t,mem_piAntidiag.mpr ⟨h,fun _ _ => mem_univ _⟩,ht⟩

/-- Mark a matched edge at site a. The test function sees the whole
vector of block sizes, including the marked edge. -/
theorem law_mark (d k : ℕ) (a : Fin q) (F : (Fin q → ℕ) → ℝ) :
    law d (k+1) (fun j => (j a : ℝ) * F j) =
      law d k (fun j => vac d j a ^ 2 * F (j + bump a)) := by
  have he : (piAntidiag univ k).map (addRightEmbedding (bump a)) ⊆ piAntidiag univ (k+1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    simp [sum_add_distrib,(mem_piAntidiag.mp hj).1]
  rw [law,law,← sum_subset he, sum_map]
  · refine sum_congr rfl fun j _ => ?_
    rw [addRightEmbedding_apply, ← mul_assoc, mass_bump, mul_assoc]
  · intro j hj hnot
    have ha : j a = 0 := by
      by_contra hn
      exact hnot (shift_mem a hj hn)
    simp [ha]

#print axioms law_mark
end KiwiLean.R552.Sparse
