import Mathlib.Data.Nat.Find
import OAI.RepresentationTheory.Saxl.Basic

/-! The largest parity-compatible triangular index, including the actual n≥65
endpoint and exact room for the enlarged staircase arms. -/
namespace KiwiLean.S0047
open OAI.Saxl
def triangle (m : ℕ) : ℕ := m*(m+1)/2
def Compatible (n m : ℕ) : Prop := triangle m ≤ n ∧ triangle m % 2 = n % 2
private instance (n : ℕ) : DecidablePred (Compatible n) := fun m => by unfold Compatible; infer_instance

def parityIndex (n : ℕ) : ℕ := Nat.findGreatest (Compatible n) n
def armRadius (n : ℕ) : ℕ := (n-triangle (parityIndex n))/2

lemma triangle_succ (m : ℕ) : triangle (m+1) = triangle m + (m+1) := by
  simpa only [triangle,staircase_card] using staircase_card_succ m

private lemma index_le_triangle (m : ℕ) : m ≤ triangle m := by
  induction m with
  | zero => omega
  | succ m ih => rw [triangle_succ]; omega

private lemma viable {n : ℕ} (hn : 65 ≤ n) : ∃ k, 10 ≤ k ∧ k ≤ n ∧ Compatible n k := by
  by_cases h : n%2=0
  · refine ⟨11,by decide,by omega,?_⟩
    change 66 ≤ n ∧ 0 = n%2; omega
  · refine ⟨10,by decide,by omega,?_⟩
    change 55 ≤ n ∧ 1 = n%2; omega

lemma parityIndex_compatible {n : ℕ} (hn : 65 ≤ n) : Compatible n (parityIndex n) := by
  obtain ⟨k,_,hk,hc⟩ := viable hn
  exact Nat.findGreatest_spec hk hc

theorem parityIndex_maximal {n k : ℕ} (hk : Compatible n k) : k ≤ parityIndex n :=
  Nat.le_findGreatest ((index_le_triangle k).trans hk.1) hk

theorem parityIndex_ge_ten {n : ℕ} (hn : 65 ≤ n) : 10 ≤ parityIndex n := by
  obtain ⟨k,hk,_,hc⟩ := viable hn
  exact hk.trans (parityIndex_maximal hc)

theorem index_decomposition {n : ℕ} (hn : 65 ≤ n) :
    n = triangle (parityIndex n) + 2 * armRadius n := by
  have H := parityIndex_compatible hn
  unfold Compatible at H; unfold armRadius; omega

private lemma tri_three (m : ℕ) : triangle (m+3) = triangle m + 3*m+6 := by
  rw [show m+3=(m+1+1)+1 by omega,triangle_succ,triangle_succ,triangle_succ]; omega

/-- At odd m the next compatible triangular number is m+1; at even m it is m+3.
The resulting strict radius bounds are used in both the small and uniform case atlases. -/
theorem index_radius_window {n : ℕ} (hn : 65 ≤ n) :
    let m := parityIndex n
    (m%2=1 → 2*armRadius n < m+1) ∧ (m%2=0 → 2*armRadius n < 3*m+6) := by
  let m := parityIndex n
  have hc : Compatible n m := parityIndex_compatible hn
  have hD : n = triangle m + 2*armRadius n := index_decomposition hn
  constructor
  · intro hm
    by_contra hb
    have H : Compatible n (m+1) := by
      unfold Compatible; rw [triangle_succ]; omega
    have K : m+1 ≤ m := parityIndex_maximal H
    omega
  · intro hm
    by_contra hb
    have H : Compatible n (m+3) := by
      unfold Compatible; rw [tri_three]; omega
    have K : m+3 ≤ m := parityIndex_maximal H
    omega

theorem index_ten_window {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n=10) :
    5 ≤ armRadius n ∧ armRadius n ≤ 17 := by
  have H := index_radius_window hn
  have hd := index_decomposition hn
  rw [hm] at hd H
  have ht : triangle 10 = 55 := rfl
  have h := H.2 (by decide)
  omega

#print axioms parityIndex_ge_ten
#print axioms index_decomposition
#print axioms index_radius_window
#print axioms index_ten_window
end KiwiLean.S0047
