import KiwiLean.S0047.FiniteTwistTable43

/-! Interpolate the clipped loads between two slots and the maximum
load. This handles the cases with several unusually tall columns. -/
namespace KiwiLean.S0047.FiniteCore.Nine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 35000

def clipped (l : List ℕ) (k : ℕ) := (l.map (min k)).sum

theorem clip_le (l : List ℕ) (k : ℕ) : clipped l k ≤ l.sum := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    change min k x+clipped l k ≤ x+l.sum
    exact Nat.add_le_add (min_le_right ..) ih

theorem clip_eq {l : List ℕ} {k : ℕ} (H : ∀ i ∈ l, i ≤ k) : clipped l k = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change min k x+clipped l k = x+l.sum
    rw [min_eq_right (H x (by simp)),ih (fun i hi=>H i (by simp [hi]))]

theorem chord {u t : ℕ} (lo : 2 ≤ t) (hi : t ≤ u)
    {l : List ℕ} (bound : ∀ i ∈ l, i ≤ u) :
    (u-t)*clipped l 2+(t-2)*l.sum ≤ (u-2)*clipped l t := by
  induction l with
  | nil => simp [clipped]
  | cons x l ih =>
    have H := ih (fun i hi=>bound i (by simp [hi]))
    have X := bound x (by simp)
    have h : (u-t)*min 2 x+(t-2)*x ≤ (u-2)*min t x := by
      by_cases small : x ≤ t
      · rw [min_eq_right small]
        have := Nat.mul_le_mul_left (u-t) (min_le_right 2 x)
        have E : u-2 = (u-t)+(t-2) := by omega
        rw [E,Nat.add_mul]
        omega
      rw [min_eq_left (by omega : t ≤ x),min_eq_left (by omega : 2 ≤ x)]
      have := Nat.mul_le_mul_left (t-2) X
      have E : (u-t)*2+(t-2)*u=(u-2)*t := by
        have A : u = (u-t)+t := by omega
        have B : t = (t-2)+2 := by omega
        have C : u-2 = (u-t)+(t-2) := by omega
        nlinarith
      omega
    change (u-t)*(min 2 x+clipped l 2)+(t-2)*(x+l.sum) ≤ (u-2)*(min t x+clipped l t)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega

theorem rank_chord {l : List ℕ} (size : l.sum = 43) (one : 10 ≤ clipped l 1)
    (bands : (27 ≤ clipped l 2 ∧ ∀ i ∈ l, i ≤ 11) ∨ (25 ≤ clipped l 2 ∧ ∀ i ∈ l, i ≤ 7))
    (t : ℕ) : exactCutBound table47.split.ds t ≤ clipped l t := by
  by_cases large : 11 ≤ t
  · have H : ∀ i ∈ l, i ≤ t := by
      intro i hi
      rcases bands with B|B
      · exact (B.2 i hi).trans large
      exact (B.2 i hi).trans (by omega)
    rw [clip_eq H,size]
    have K : (sortHigh table47.split.ds).length = 11 := by decide +kernel
    have top : exactCutBound table47.split.ds t = 43 := by
      by_cases eq : t = 11
      · subst t
        decide +kernel
      unfold exactCutBound exactCutThreshold
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (sortHigh table47.split.ds).length ≤ t-1)]
      change 0*t+(table47.split.ds.map (· - 0)).sum = 43
      rw [Nat.zero_mul]
      decide +kernel
    exact top.le
  by_cases small : t ≤ 1
  · rcases (by omega : t=0 ∨ t=1) with rfl|rfl
    · exact Nat.zero_le _
    exact one
  rcases bands with B|B
  · have H := chord (t:=t) (by omega) (by omega) B.2
    have J := Nat.mul_le_mul_left (11-t) B.1
    have K : ∀ t ∈ List.range 11, 2 ≤ t →
        9*exactCutBound table47.split.ds t ≤ (11-t)*27+(t-2)*43 := by decide +kernel
    have E := K t (List.mem_range.mpr (by omega)) (by omega)
    rw [size] at H
    omega
  by_cases hi : t ≤ 7
  · have H := chord (t:=t) (by omega) hi B.2
    have J := Nat.mul_le_mul_left (7-t) B.1
    have K : ∀ t ∈ List.range 8, 2 ≤ t →
        5*exactCutBound table47.split.ds t ≤ (7-t)*25+(t-2)*43 := by decide +kernel
    have E := K t (List.mem_range.mpr (by omega)) (by omega)
    rw [size] at H
    omega
  rw [clip_eq (fun i h => (B.2 i h).trans (by omega)),size]
  have K : ∀ t ∈ List.range 11, exactCutBound table47.split.ds t ≤ 43 := by decide +kernel
  exact K t (List.mem_range.mpr (by omega))

#print axioms rank_chord
end
end KiwiLean.S0047.FiniteCore.Nine
