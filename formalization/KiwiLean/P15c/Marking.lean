module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
## Marking positions to isolate the dependencies (§2)

The index type represents all positions in the chosen blocks. For a family
`c : ι → E`, its relations are the kernel of `Fintype.linearCombination F c`.
The argument only uses finiteness of the index type, so the field and the
ambient module need no finiteness hypotheses.
-/

@[expose] public section
namespace KiwiLean.P15c
open Finset Submodule

variable {F ι E : Type} [Field F] [Fintype ι] [AddCommGroup E] [Module F E]

/-- On the relation space R, choose a basis among the coordinate maps at
the positions outside M. A relation vanishing on this basis vanishes at
every position outside M. -/
private lemma one_round (R : Submodule F (ι → F)) (M : Finset ι) :
    ∃ B : Finset ι, Disjoint M B ∧ B.card ≤ Module.finrank F R ∧
      ∀ a ∈ R, (∀ i ∈ B, a i = 0) → ∀ i ∉ M, a i = 0 := by
  classical
  let e (i : ι) : Module.Dual F R := (LinearMap.proj i).comp R.subtype
  obtain ⟨b, hb, _, hspan, hind⟩ := exists_linearIndepOn_extension (linearIndepOn_empty F e)
    (Set.empty_subset (M : Set ι)ᶜ)
  refine ⟨b.toFinset, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro i hi h
    exact hb (Set.mem_toFinset.mp h) hi
  · rw [Set.toFinset_card, ← Subspace.dual_finrank_eq (V := R) (K := F)]
    exact hind.linearIndependent.fintype_card_le_finrank
  · intro a ha hzero i hi
    let r : R := ⟨a, ha⟩
    have he : e i ∈ span F (e '' b) := hspan ⟨i, hi, rfl⟩
    suffices ∀ f ∈ span F (e '' b), f r = 0 from this (e i) he
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, hj, rfl⟩ := hf
      exact hzero j (Set.mem_toFinset.mpr hj)
    | zero => rfl
    | add f g _ _ hf hg => simp [hf, hg]
    | smul a f _ hf => simp [hf]

/-- After n rounds any relation nonzero outside M must use at least n
positions of M. Here T is any candidate set containing those positions. -/
private lemma marking_rounds (R : Submodule F (ι → F)) (n : ℕ) :
    ∃ M : Finset ι, M.card ≤ n * Module.finrank F R ∧
      ∀ a ∈ R, ∀ T : Finset ι, T.card < n →
        (∀ i ∈ M, i ∉ T → a i = 0) → ∀ i ∉ M, a i = 0 := by
  classical
  induction n with
  | zero =>
    exact ⟨∅, by simp, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨M, hsize, ih⟩ := ih
    obtain ⟨B, hd, hc, hB⟩ := one_round R M
    refine ⟨M ∪ B, ?_, ?_⟩
    · rw [card_union_of_disjoint hd, Nat.succ_mul]
      exact Nat.add_le_add hsize hc
    intro a ha T hT hs i hi
    have hiM : i ∉ M := fun h => hi (mem_union_left _ h)
    by_cases h : ∀ j ∈ B, a j = 0
    · exact hB a ha h i hiM
    push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have hjT : j ∈ T := by
      by_contra hjT
      exact hne (hs j (mem_union_right _ hj) hjT)
    have hcard : (T.erase j).card < n := by
      have := card_erase_add_one hjT
      omega
    refine ih a ha (T.erase j) hcard ?_ i hiM
    intro k hk hkT
    refine hs k (mem_union_left _ hk) (fun h => hkT (mem_erase.mpr ⟨?_, h⟩))
    exact fun h => disjoint_left.mp hd hk (h.symm ▸ hj)

/-- Extend coefficients of a restricted family by zero without changing
the value of the linear combination. -/
private lemma extend_coefficients (c : ι → E) {p : ι → Prop} [Fintype (Subtype p)]
    (a : Subtype p → F) :
    ∃ b : ι → F, Fintype.linearCombination F c b = ∑ i, a i • c i ∧
      (∀ i : Subtype p, b i = a i) ∧ (∀ i, ¬p i → b i = 0) := by
  classical
  let b (i : ι) := if h : p i then a ⟨i, h⟩ else 0
  have on (i : Subtype p) : b i = a i := by simp [b, i.property]
  have off (i : ι) (hi : ¬p i) : b i = 0 := by simp [b, hi]
  refine ⟨b, ?_, on, off⟩
  rw [Fintype.linearCombination_apply, ← Fintype.sum_subtype_add_sum_subtype p]
  have zero (i : {x // ¬ p x}) : b i = 0 := off i i.property
  simp [on, zero]
  congr 1
  ext i
  simp

/-- For any s, mark at most s+1 times the relation dimension. The unmarked
family is independent, and its span has trivial intersection with the span of
every subfamily of at most s marked positions. Both families are indexed by
subtypes so that repeated forms at different positions remain distinct indices. -/
theorem exists_marked (F : Type) [Field F] {ι E : Type} [Fintype ι] [AddCommGroup E]
    [Module F E] (c : ι → E) (s : ℕ) :
    ∃ M : Finset ι, M.card ≤ (s + 1) * Module.finrank F (LinearMap.ker
        (Fintype.linearCombination F c)) ∧
      LinearIndependent F (fun i : ↥((M : Set ι)ᶜ) => c i) ∧
      ∀ T : Finset ι, T ⊆ M → T.card ≤ s →
        Disjoint (span F (Set.range fun i : ↥((M : Set ι)ᶜ) => c i))
          (span F (Set.range fun i : T => c i)) := by
  classical
  obtain ⟨M, hsize, hmark⟩ :=
    marking_rounds (LinearMap.ker (Fintype.linearCombination F c)) (s + 1)
  refine ⟨M, hsize, ?_, ?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    obtain ⟨b, hb, hon, hoff⟩ := extend_coefficients c a
    have hr := LinearMap.mem_ker.mpr (hb.trans ha)
    have h := hmark b hr ∅ (by simp) (fun j hj _ => hoff j (fun h => h hj))
    exact (hon i).symm.trans (h i i.property)
  intro T hsub hcard
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun F).mp hx
  obtain ⟨b, hb⟩ := (mem_span_range_iff_exists_fun F).mp hy
  obtain ⟨u, hu, huon, huoff⟩ := extend_coefficients c a
  obtain ⟨v, hv, _, hvoff⟩ := extend_coefficients c b
  have hr : u - v ∈ LinearMap.ker (Fintype.linearCombination F c) := by
    rw [LinearMap.mem_ker, map_sub, hu, hv, ha, hb, sub_self]
  have hs : ∀ i ∈ M, i ∉ T → (u - v) i = 0 := by
    intro i hi hit
    rw [Pi.sub_apply, huoff i (fun h => h hi), hvoff i hit, sub_self]
  have h := hmark _ hr T (Nat.lt_succ_of_le hcard) hs
  rw [← ha]
  refine sum_eq_zero fun i _ => ?_
  have hi : (i : ι) ∉ M := i.property
  have hit : (i : ι) ∉ T := fun ht => hi (hsub ht)
  have hz := h i hi
  rw [Pi.sub_apply, hvoff i hit, sub_zero, huon] at hz
  rw [hz, zero_smul]

end KiwiLean.P15c
