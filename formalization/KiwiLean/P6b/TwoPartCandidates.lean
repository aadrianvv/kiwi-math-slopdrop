import KiwiLean.P6b.TwoPartStar

/-! P6b §4: the construction sides of both two-part candidate bounds.
Q is now the manuscript's number of isolated vertices, including zero.
The two masses differ by O(1/N), uniformly in the edge deficit. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Filter Topology
noncomputable section

/-- Natural ceiling already takes the maximum with zero. -/
def edgeDeficit (p : ℝ) (n m j : ℕ) : ℕ :=
  ⌈(1-p)*(n.choose 2 : ℝ) - ((m*j : ℕ) : ℝ)⌉₊

def plusFactor (b : ℝ) (Q h : ℕ) : ℝ :=
  if Q = 0 then 1/((h : ℝ)+1) else U b h

/-- Reciprocal of the second multiplier V in the statement. -/
def minusCost (b : ℝ) (Q h : ℕ) : ℝ :=
  if Q = 0 then (h : ℝ)+1 else series b h

theorem edgeDeficit_le_iff (p : ℝ) (n m j h : ℕ) :
    edgeDeficit p n m j ≤ h ↔ (1-p)*(n.choose 2 : ℝ) ≤ ((m*j+h : ℕ) : ℝ) := by
  rw [edgeDeficit,Nat.ceil_le,Nat.cast_add,sub_le_iff_le_add,add_comm (h : ℝ)]

theorem coreFraction_eq (m j : ℕ) : coreFraction m j = 1/((m+j).choose m : ℝ) := by
  have hc : 0 < ((m+j).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
  have H := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m j)
  rw [Nat.add_sub_cancel_left] at H
  rw [coreFraction,div_eq_div_iff (by positivity) hc.ne',one_mul,mul_comm _ ((m+j).choose m : ℝ),
    ← mul_assoc]
  exact_mod_cast H

/-- Both one-sided extremal inequalities for every admissible candidate,
not just a sequence where Q or the integer deficit eventually stabilizes. -/
theorem finite_candidates {p : ℝ} {n m j Q h : ℕ} (hn : n = m+j+Q) (hm : 0 < m)
    (hd : edgeDeficit p n m j ≤ h) (hh : h < j) :
    coreFraction m j * plusFactor (mass m j) Q h ≤ (fPlus n (1-p) : ℝ)/n.factorial ∧
    (fMinus n p : ℝ) * coreFraction m j ≤ minusCost (smallFrac m j) Q h := by
  subst n
  have ht := (edgeDeficit_le_iff ..).mp hd
  cases Q with
  | zero =>
    simpa only [Nat.add_zero,plusFactor,minusCost,ite_true,mul_one_div] using
      star_candidates m hh ht
  | succ q =>
    have h₁ := upper_candidate m q hh.le ht
    have h₂ := lower_candidate m q hh.le ht
    simp only [plusFactor,minusCost,Nat.succ_ne_zero,ite_false]
    refine ⟨h₁,?_⟩
    rw [coreFraction_eq,mul_one_div]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) (by positivity)).trans
      (sub_nonneg.mp (placement_gap hm hh.le).1)

/-- An explicit finite error for substituting any limiting b in [0,1).
The error in each multiplier is independent of Q and h. -/
theorem limiting_candidates {p b : ℝ} {n m j Q h : ℕ} (hn : n = m+j+Q) (hm : 0 < m)
    (hd : edgeDeficit p n m j ≤ h) (hh : h < j) (hb : 0 ≤ b) (hb' : b < 1) :
    coreFraction m j * (plusFactor b Q h - |mass m j-b|) ≤
      (fPlus n (1-p) : ℝ)/n.factorial ∧
    (fMinus n p : ℝ) * coreFraction m j ≤
      minusCost b Q h + |smallFrac m j-b|/((1-smallFrac m j)*(1-b)) := by
  obtain ⟨h₁,h₂⟩ := finite_candidates hn hm hd hh
  have hc : 0 ≤ coreFraction m j := by unfold coreFraction; positivity
  have hs : smallFrac m j < 1 := smallFrac_lt hm j
  constructor
  · refine (mul_le_mul_of_nonneg_left ?_ hc).trans h₁
    by_cases hQ : Q = 0
    · simp only [plusFactor,ite_eq_left hQ]
      exact sub_le_self _ (abs_nonneg _)
    · simp only [plusFactor,ite_eq_right hQ]
      linarith only [(abs_le.mp (U_lipschitz h (mass m j) b)).1]
  · refine h₂.trans ?_
    by_cases hQ : Q = 0
    · simp only [minusCost,ite_eq_left hQ]
      exact le_add_of_nonneg_right (div_nonneg (abs_nonneg _)
        (mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hb'.le)))
    · simp only [minusCost,ite_eq_right hQ]
      have hp : 0 ≤ smallFrac m j := by unfold smallFrac; positivity
      linarith only [(abs_le.mp (series_lipschitz hp hs hb hb' h)).2]

#print axioms edgeDeficit_le_iff
#print axioms finite_candidates
#print axioms limiting_candidates
end
end KiwiLean.P6b.TwoPart
