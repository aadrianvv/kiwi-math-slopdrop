module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# The reflected sign test for a colex tail block

The same reflection about (d+1)/2 compares the lower and upper weight
windows for every intermediate degree j. This supplies the arithmetic
sign test in §6; it does not yet partition a colex prefix into blocks.
-/

namespace KiwiLean.R401.TailBlockSign

open Finset

def lowWeights (i j p r : ℕ) : Finset ℕ := Icc p r ∩ Icc (i+1) j

def highWeights (d i j p r : ℕ) : Finset ℕ := Icc p r ∩ Icc (d-j+1) (d-i)

theorem high_card_le_low_of_sum_le {d i j p r : ℕ} (ij : i ≤ j) (half : 2*j ≤ d)
    (side : p+r ≤ d+1) :
    (highWeights d i j p r).card ≤ (lowWeights i j p r).card := by
  apply Finset.card_le_card_of_injOn (fun x => d+1-x)
  · intro x hx
    change x ∈ highWeights d i j p r at hx
    change d+1-x ∈ lowWeights i j p r
    simp only [highWeights, lowWeights, mem_inter, mem_Icc] at hx ⊢
    obtain ⟨⟨px,xr⟩,⟨low,high⟩⟩ := hx
    omega
  · intro x hx y hy eq
    change x ∈ highWeights d i j p r at hx
    change y ∈ highWeights d i j p r at hy
    change d+1-x = d+1-y at eq
    simp only [highWeights, mem_inter, mem_Icc] at hx hy
    exact (by omega : x = y)

theorem low_card_le_high_of_sum_ge {d i j p r : ℕ} (_ij : i ≤ j) (half : 2*j ≤ d)
    (side : d+1 ≤ p+r) :
    (lowWeights i j p r).card ≤ (highWeights d i j p r).card := by
  apply Finset.card_le_card_of_injOn (fun x => d+1-x)
  · intro x hx
    change x ∈ lowWeights i j p r at hx
    change d+1-x ∈ highWeights d i j p r
    simp only [lowWeights, highWeights, mem_inter, mem_Icc] at hx ⊢
    obtain ⟨⟨px,xr⟩,⟨low,high⟩⟩ := hx
    omega
  · intro x hx y hy eq
    change x ∈ lowWeights i j p r at hx
    change y ∈ lowWeights i j p r at hy
    change d+1-x = d+1-y at eq
    simp only [lowWeights, mem_inter, mem_Icc] at hx hy
    exact (by omega : x = y)

theorem full_block_nonnegative {d i j p : ℕ} (ij : i ≤ j) (half : 2*j ≤ d) :
    (lowWeights i j p (d-i)).card ≤ (highWeights d i j p (d-i)).card := by
  by_cases large : d+1 ≤ p+(d-i)
  · exact low_card_le_high_of_sum_ge ij half large
  · apply Finset.card_le_card_of_injOn (fun x => d+1-x)
    · intro x hx
      change x ∈ lowWeights i j p (d-i) at hx
      change d+1-x ∈ highWeights d i j p (d-i)
      simp only [lowWeights, highWeights, mem_inter, mem_Icc] at hx ⊢
      obtain ⟨⟨px,xr⟩,⟨low,high⟩⟩ := hx
      omega
    · intro x hx y hy eq
      change x ∈ lowWeights i j p (d-i) at hx
      change y ∈ lowWeights i j p (d-i) at hy
      change d+1-x = d+1-y at eq
      simp only [lowWeights, mem_inter, mem_Icc] at hx hy
      exact (by omega : x = y)

theorem full_block_zero_of_small_tail {d i j p : ℕ} (ij : i ≤ j) (half : 2*j ≤ d)
    (small : p ≤ i+1) :
    (highWeights d i j p (d-i)).card = (lowWeights i j p (d-i)).card := by
  exact le_antisymm (high_card_le_low_of_sum_le ij half (by omega))
    (full_block_nonnegative ij half)

end KiwiLean.R401.TailBlockSign
