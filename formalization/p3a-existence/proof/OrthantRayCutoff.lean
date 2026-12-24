import AffineCellSparsityHandoff

namespace KiwiLean.P3a
open scoped BigOperators Classical

def rayAllowed {σ : Type*} (a v x : σ→ℕ) : Prop :=
  ∀ i,v i=0 → x i≤a i

theorem rayAllowed_iff_eventual {σ : Type*} [Fintype σ] (a v x : σ→ℕ) :
    rayAllowed a v x ↔ ∃ k : ℕ,x≤a+k • v := by
  constructor
  · intro h
    let k := ∑ i,x i
    refine ⟨k,fun i => ?_⟩
    change x i≤a i+k*v i
    by_cases hz : v i=0
    · simpa [hz] using h i hz
    · have hxi : x i≤k := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
      exact hxi.trans ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)).trans (Nat.le_add_left _ _))
  · rintro ⟨k,hk⟩ i hi
    have H := hk i
    change x i≤a i+k*v i at H
    simpa [hi] using H

noncomputable def orthantRayStart {σ : Type*} [Fintype σ] (a v x : σ→ℕ)
    (h : rayAllowed a v x) : ℕ :=
  Nat.find ((rayAllowed_iff_eventual a v x).mp h)

theorem orthantRayStart_iff {σ : Type*} [Fintype σ] (a v x : σ→ℕ)
    (h : rayAllowed a v x) (k : ℕ) :
    x≤a+k • v ↔ orthantRayStart a v x h≤k := by
  constructor
  · exact Nat.find_min' ((rayAllowed_iff_eventual a v x).mp h)
  · intro hk i
    have hh := Nat.find_spec ((rayAllowed_iff_eventual a v x).mp h) i
    change x i ≤ a i+orthantRayStart a v x h*v i at hh
    change x i ≤ a i+k*v i
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

theorem ray_allowed_same_fiber {σ : Type*} {a b v x : σ→ℕ}
    (h : ∀ i,v i=0 → a i=b i) :
    rayAllowed a v x ↔ rayAllowed b v x := by
  constructor
  · intro H i hi
    rw [←h i hi]
    exact H i hi
  · intro H i hi
    rw [h i hi]
    exact H i hi

theorem ray_allowed_translate_orthant {σ : Type*} (a b v x : σ→ℕ) :
    rayAllowed (a+b) v x ↔ rayAllowed a v (x-b) := by
  change (∀ i,v i=0 → x i≤a i+b i) ↔ (∀ i,v i=0 → x i-b i≤a i)
  simp only [tsub_le_iff_right]

theorem orthantRayStart_translate {σ : Type*} [Fintype σ] (a b v x : σ→ℕ)
    (h : rayAllowed (a+b) v x) :
    orthantRayStart (a+b) v x h=orthantRayStart a v (x-b)
      ((ray_allowed_translate_orthant a b v x).mp h) := by
  apply Nat.le_antisymm
  · apply (orthantRayStart_iff _ _ _ _ _).mp
    have H := (orthantRayStart_iff a v (x-b) ((ray_allowed_translate_orthant a b v x).mp h) _).mpr le_rfl
    intro i
    have H' := H i
    change x i-b i≤a i+_ * v i at H'
    change x i≤a i+b i+_ * v i
    omega
  · apply (orthantRayStart_iff _ _ _ _ _).mp
    have H := (orthantRayStart_iff (a+b) v x h _).mpr le_rfl
    intro i
    have H' := H i
    change x i≤a i+b i+_ * v i at H'
    change x i-b i≤a i+_ * v i
    omega

#print axioms orthantRayStart_translate
end KiwiLean.P3a
