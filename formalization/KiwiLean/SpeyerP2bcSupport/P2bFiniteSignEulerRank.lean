module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped BigOperators

theorem alternating_adjacent_cancel (b : ℕ → ℤ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (-1:ℤ)^i*(b i+b (i+1))) =
      b 0-(-1:ℤ)^N*b N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

/-- Finite Euler–Poincaré at the level of dimensions. The two boundary
dimensions at the ends of the interval must be zero. -/
theorem signed_sum_of_concentrated_homology (b c h : ℕ → ℤ)
    (N k : ℕ) (hk : k < N)
    (hb₀ : b 0 = 0) (hbN : b N = 0)
    (hd : ∀ i < N, c i = h i + (b i+b (i+1)))
    (hh : ∀ i < N, i ≠ k → h i = 0) :
    (∑ i ∈ Finset.range N, (-1:ℤ)^i*c i) = (-1:ℤ)^k*h k := by
  have H := alternating_adjacent_cancel b N
  rw [hb₀,hbN,mul_zero,sub_zero] at H
  calc
    _ = ∑ i ∈ Finset.range N, ((-1:ℤ)^i*h i + (-1:ℤ)^i*(b i+b (i+1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hd i (Finset.mem_range.mp hi),mul_add]
    _ = _ := by
      rw [Finset.sum_add_distrib,H,add_zero]
      exact Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk) (fun i hi hn => by
        rw [hh i (Finset.mem_range.mp hi) hn,mul_zero])

theorem signed_sum_has_homology_sign (b c h : ℕ → ℤ)
    (N k : ℕ) (hk : k < N)
    (hb₀ : b 0 = 0) (hbN : b N = 0)
    (hd : ∀ i < N, c i = h i + (b i+b (i+1)))
    (hh : ∀ i < N, i ≠ k → h i = 0) (hn : 0 ≤ h k) :
    0 ≤ (-1:ℤ)^k * (∑ i ∈ Finset.range N, (-1:ℤ)^i*c i) := by
  rw [signed_sum_of_concentrated_homology b c h N k hk hb₀ hbN hd hh,←mul_assoc,←pow_add,
    ←two_mul,pow_mul]
  simpa using hn

section
variable {K : Type*} [Field K] (V : ℕ → Type*)
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]

noncomputable def incomingRank (d : ∀ i, V i →ₗ[K] V (i+1)) : ℕ → ℤ
  | 0 => 0
  | i+1 => Module.finrank K (d i).range

theorem signed_sum_of_exact_away (d : ∀ i, V i →ₗ[K] V (i+1))
    (N k : ℕ) (hk : k < N)
    (hN : incomingRank V d N = 0)
    (hs : ∀ i, (d i).range ≤ (d (i+1)).ker)
    (h₀ : 0 ≠ k → (d 0).ker = ⊥)
    (he : ∀ i, i+1 < N → i+1 ≠ k → (d i).range = (d (i+1)).ker) :
    0 ≤ (-1:ℤ)^k * (∑ i ∈ Finset.range N, (-1:ℤ)^i*(Module.finrank K (V i) : ℤ)) := by
  let b := incomingRank V d
  let h (i : ℕ) : ℤ := (Module.finrank K (d i).ker : ℤ)-b i
  apply signed_sum_has_homology_sign b _ h N k hk rfl hN
  · intro i _
    have E := LinearMap.finrank_range_add_finrank_ker (d i)
    have E₁ : (Module.finrank K (d i).range : ℤ) + (Module.finrank K (d i).ker : ℤ) =
        (Module.finrank K (V i) : ℤ) := by exact_mod_cast E
    change (Module.finrank K (V i) : ℤ) =
      ((Module.finrank K (d i).ker : ℤ)-b i) + (b i+(Module.finrank K (d i).range : ℤ))
    linarith
  · intro i hi hn
    cases i with
    | zero => simp [h,b,incomingRank,h₀ hn]
    | succ i =>
      change (Module.finrank K (d (i+1)).ker : ℤ)-(Module.finrank K (d i).range : ℤ) = 0
      rw [he i hi hn,sub_self]
  · cases k with
    | zero => simp [h,b,incomingRank]
    | succ k =>
      change 0 ≤ (Module.finrank K (d (k+1)).ker : ℤ)-(Module.finrank K (d k).range : ℤ)
      exact sub_nonneg.mpr (by exact_mod_cast Submodule.finrank_mono (hs k))
end

#print axioms signed_sum_of_exact_away
#print axioms signed_sum_of_concentrated_homology
#print axioms signed_sum_has_homology_sign
end KiwiLean.Speyer.Structure.Cells
