import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset
namespace KiwiLean.Wave1_1

def sweepWeight (d : ℕ) : ℤ := (-1)^d

def atMarker (d l u k : ℕ) : ℤ :=
  if d=0 then (if k=l then 1 else 0)
  else if l<k ∧ k<u then sweepWeight (d-1) else 0

def atGap (d l u k : ℕ) : ℤ :=
  if d=0 then 0
  else if l≤k ∧ k<u then sweepWeight (d-1) else 0

/-- The signed length of an open interval in a finite subdivision of a
line is minus one; a marked point has weight plus one. -/
theorem sweep_single_cell (m d l u : ℕ) (hl : l ≤ u) (hu : u ≤ m)
    (hd : d ≠ 0 → l < u) :
    (∑ k ∈ range (m+1), atMarker d l u k) -
      (∑ k ∈ range m, atGap d l u k) = sweepWeight d := by
  classical
  by_cases ht : d=0
  · subst d
    have h : l ∈ range (m+1) := mem_range.mpr (by omega)
    simp [atMarker, atGap, sweepWeight, h]
  · simp only [atMarker,atGap,ite_eq_right ht]
    let C := sweepWeight (d-1)
    have hm : (range (m+1)).filter (fun k => l<k ∧ k<u) = Ioo l u := by
      ext k; simp only [mem_filter,mem_range,mem_Ioo]
      omega
    have hg : (range m).filter (fun k => l≤k ∧ k<u) = Ico l u := by
      ext k; simp only [mem_filter,mem_range,mem_Ico]
      omega
    change (∑ k ∈ range (m+1), if l<k ∧ k<u then C else 0) -
      (∑ k ∈ range m, if l≤k ∧ k<u then C else 0) = sweepWeight d
    rw [← Finset.sum_filter,← Finset.sum_filter,hm,hg,Finset.sum_const,Finset.sum_const,
      Nat.card_Ioo,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul]
    have h : u-l = (u-l-1)+1 := by have := hd ht; omega
    have hZ : (↑(u-l) : ℤ) = ↑(u-l-1) + 1 := by exact_mod_cast h
    rw [hZ]
    have hD : d = (d-1)+1 := by omega
    conv_rhs => rw [hD,sweepWeight,pow_succ]
    change _ = C * (-1)
    ring

/-- Combinatorial part of Euler integration over a line. Markers and gaps
each have slice Euler value one. Positive-dimensional open cells occupy
an open interval in the line and points occupy a single marker. -/
theorem sweep_euler_integrates {F : Type*} (S : Finset F) (m : ℕ)
    (dim lo hi : F → ℕ)
    (hL : ∀ f ∈ S, lo f ≤ hi f)
    (hU : ∀ f ∈ S, hi f ≤ m)
    (hD : ∀ f ∈ S, dim f ≠ 0 → lo f < hi f)
    (hmark : ∀ k ≤ m, ∑ f ∈ S, atMarker (dim f) (lo f) (hi f) k = 1)
    (hgap : ∀ k < m, ∑ f ∈ S, atGap (dim f) (lo f) (hi f) k = 1) :
    ∑ f ∈ S, sweepWeight (dim f) = 1 := by
  have hM : ∑ k ∈ range (m+1), ∑ f ∈ S, atMarker (dim f) (lo f) (hi f) k = (m+1:ℤ) := by
    calc
      _ = ∑ k ∈ range (m+1), (1:ℤ) := sum_congr rfl (fun k hk =>
          hmark k (Nat.le_of_lt_succ (mem_range.mp hk)))
      _ = _ := by simp
  have hG : ∑ k ∈ range m, ∑ f ∈ S, atGap (dim f) (lo f) (hi f) k = (m:ℤ) := by
    calc
      _ = ∑ k ∈ range m, (1:ℤ) := sum_congr rfl (fun k hk => hgap k (mem_range.mp hk))
      _ = _ := by simp
  rw [Finset.sum_comm] at hM hG
  have h := congrArg₂ (fun x y : ℤ => x-y) hM hG
  rw [← Finset.sum_sub_distrib] at h
  have H : ∑ f ∈ S, ((∑ k ∈ range (m+1), atMarker (dim f) (lo f) (hi f) k) -
    (∑ k ∈ range m, atGap (dim f) (lo f) (hi f) k)) =
    ∑ f ∈ S, sweepWeight (dim f) :=
    sum_congr rfl (fun f hf => sweep_single_cell m _ _ _ (hL f hf) (hU f hf) (hD f hf))
  rw [H] at h
  linarith

#print axioms sweep_euler_integrates
end KiwiLean.Wave1_1
