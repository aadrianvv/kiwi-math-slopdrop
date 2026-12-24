import KiwiLean.P6b.TwoPartWindowLimit
import KiwiLean.P6b.TwoPartLocalized

/-! A common notation for the two different objectives. The reciprocal
flag controls both the numerator being compared and the phase multiplier.
The graph is never altered when the numerator comes from a poset. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Finset Filter
open scoped Topology Classical
noncomputable section

def multiplier (lower : Bool) (b : ℝ) (q h : ℕ) :=
  if lower then 1 / minusCost b q h else plusFactor b q h

def best (lower : Bool) (p : ℝ) (n : ℕ) :=
  if lower then Mminus p (displacementCap p) (isolateCap p) n
  else Mplus p (displacementCap p) (isolateCap p) n

variable {b p : ℝ} {q n j : ℕ}

theorem multiplier_no_holes (lower : Bool) (b : ℝ) (h : ℕ) :
    multiplier lower b 0 h = 1/((h:ℝ)+1) := by
  cases lower <;> simp [multiplier,minusCost,plusFactor]

theorem multiplier_no_burden (lower : Bool) (b : ℝ) (q : ℕ) :
    multiplier lower b q 0 = 1 := by
  by_cases h : q = 0
  · rw [h,multiplier_no_holes]; norm_num
  · cases lower <;> simp [multiplier,minusCost,plusFactor,series,U,h]

theorem multiplier_bounds (lower : Bool) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hq : q ≠ 0) (h : ℕ) : 1/2 ≤ multiplier lower b q h ∧ multiplier lower b q h ≤ 1 := by
  have hb₁ : b < 1 := by linarith
  cases lower
  · change 1/2 ≤ plusFactor b q h ∧ plusFactor b q h ≤ 1
    rw [plusFactor,ite_eq_right hq]
    exact ⟨by unfold U; linarith only [hb',show 0 ≤ b/((h:ℝ)+1) by positivity],
      (U_interval hb hb₁.le h).2⟩
  · have hh := minusCost_ge_one hb q h
    have hu : minusCost b q h ≤ 2 := by
      rw [minusCost,ite_eq_right hq]
      apply (series_upper hb hb₁ h).trans
      rw [div_le_iff₀ (sub_pos.mpr hb₁)]
      linarith
    change 1/2 ≤ 1/minusCost b q h ∧ 1/minusCost b q h ≤ 1
    have hp := zero_lt_one.trans_le hh
    exact ⟨one_div_le_one_div_of_le hp hu,(div_le_one hp).mpr hh⟩

theorem candidate_le (lower : Bool)
    (h : (q,j) ∈ candidates p (displacementCap p) (isolateCap p) n) :
    exponential p q (offset p n j) * multiplier lower (smallMass 1 p) q (burden p n q j) ≤
      best lower p n := by
  cases lower
  · exact le_maximum h (fun z ↦ plusScore p n z.1 z.2 (burden p n z.1 z.2))
  · have hh := le_maximum h (fun z ↦ minusScore p n z.1 z.2 (burden p n z.1 z.2))
    change exponential p q (offset p n j) * (1/minusCost (smallMass 1 p) q (burden p n q j)) ≤ _
    rw [← mul_div_assoc,mul_one]
    exact hh

theorem best_lower (lower : Bool) (hl : 1/2 < p) (hu : p < 1) :
    ∀ᶠ n in atTop, Real.exp (-slope p) ≤ best lower p n := by
  obtain ⟨_,_,_,_,hd,hq⟩ := window_positive hl hu
  filter_upwards [maxima_baseline hl hu hd hq] with n hn
  cases lower
  · exact hn.2.1
  · exact hn.2.2

structure Competitor {V : Type} [Fintype V] [DecidableEq V]
    (lower : Bool) (p : ℝ) (G : SimpleGraph V) (x : ℝ) : Prop where
  le : x ≤ gridVolume G
  fromOrder : lower = true → ∃ O : PartialOrder V,
    G = (@compGraph V O)ᶜ ∧
    (@comparisons V _ O:ℝ) ≤ p*((Fintype.card V).choose 2:ℝ) ∧
    x * (@extensions V _ _ O:ℝ) ≤ 1

#print axioms multiplier_bounds
#print axioms candidate_le
#print axioms best_lower
end
end KiwiLean.P6b.TwoPart
