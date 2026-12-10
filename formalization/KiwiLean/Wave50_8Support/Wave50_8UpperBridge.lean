module

public import KiwiLean.Wave50_8Support.Wave50_8Eventually
public import KiwiLean.Wave50_8Support.Wave50_8ConvexError

@[expose] public section

open scoped BigOperators Topology
open Filter Real
namespace KiwiLean.Wave50_8

/-- Precisely the estimates needed from the character side; the
off-list constructor takes individual divisors rather than assuming
the needed uniform remainder. -/
inductive RowEstimate (n : ℕ) (C E : ℝ) : Prop where
  | standard (h : |E| = 1/((n:ℝ)-1))
  | pair (h : |E| ≤ if Even n then 1/((n:ℝ)-3) else 0)
  | exterior (h : |E| ≤ if Even n then ((n:ℝ)+2)/(((n:ℝ)-1)*((n:ℝ)-2))
        else 2/(((n:ℝ)-1)*((n:ℝ)-2)))
  | other (f : ℝ) (g : ℕ → ℝ) (hf : (n:ℝ)^3/12 ≤ f)
      (hg : ∀ d ∈ n.divisors, 1 < d →
        |g d| ≤ C * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(-1/(2*(d:ℝ))) * f^(-(1-1/(d:ℝ))))
      (hE : E = ∑ d ∈ n.divisors.filter (fun d => 1 < d), g d)

theorem eventually_uniform_row_bounds (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ E : ℝ, RowEstimate n C E →
      |E| ≤ 1/(n:ℝ)+10/(n:ℝ)^2 ∧ (¬ Even n → |E| ≤ 1/((n:ℝ)-1)) := by
  filter_upwards [offList_eventually_below_one_over_n C, eventually_ge_atTop (10:ℕ)]
    with n H hn E hE
  have hnR : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  have HN : 1/(n:ℝ) ≤ 1/(n:ℝ)+10/(n:ℝ)^2 := le_add_of_nonneg_right (by positivity)
  have HS : 1/(n:ℝ) ≤ 1/((n:ℝ)-1) :=
    one_div_le_one_div_of_le hn1 (by linarith)
  have HO : 1/((n:ℝ)-1) ≤ 1/(n:ℝ)+10/(n:ℝ)^2 :=
    (low_normalized_even_bound n hnR).1
  cases hE with
  | standard h => exact ⟨h.le.trans HO,fun _ => h.le⟩
  | pair h =>
    by_cases hEven : Even n
    · simp only [ite_eq_left hEven] at h
      exact ⟨h.trans (low_normalized_even_bound n hnR).2.1,fun hO => (hO hEven).elim⟩
    · simp only [ite_eq_right hEven] at h
      exact ⟨h.trans (by positivity),fun _ => h.trans (by positivity)⟩
  | exterior h =>
    by_cases hEven : Even n
    · simp only [ite_eq_left hEven] at h
      exact ⟨h.trans (low_normalized_even_bound n hnR).2.2,fun hO => (hO hEven).elim⟩
    · simp only [ite_eq_right hEven] at h
      have hh := h.trans (low_normalized_odd_bound n (by linarith))
      exact ⟨hh.trans HO,fun _ => hh⟩
  | other f g hf hg hEq =>
    have hh : |E| ≤ 1/(n:ℝ) := hEq ▸ (offList_divisor_sum n (by omega) C hC f hf g hg).trans H
    exact ⟨hh.trans HN,fun _ => hh.trans HS⟩

/-- All positive ribbon combinations simultaneously inherit both upper
bounds. A descent family attaining 1/(n−1) then makes the odd bound
exact by exact_max_of_upper_and_witness. -/
theorem eventually_uniform_ribbon_bounds {ι : Type*} (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : Finset ι) (w d E : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, 0 < d i) →
      (0 < ∑ i ∈ s, w i*d i) → (∀ i ∈ s, RowEstimate n C (E i/d i)) →
      |(∑ i ∈ s, w i*E i)/(∑ i ∈ s, w i*d i)| ≤ 1/(n:ℝ)+10/(n:ℝ)^2 ∧
        (¬ Even n → |(∑ i ∈ s, w i*E i)/(∑ i ∈ s, w i*d i)| ≤ 1/((n:ℝ)-1)) := by
  filter_upwards [eventually_uniform_row_bounds C hC] with n H s w d E hw hd hD hRows
  have H' (i : ι) (hi : i ∈ s) :
      |E i|/(d i) ≤ 1/(n:ℝ)+10/(n:ℝ)^2 ∧
        (¬ Even n → |E i|/(d i) ≤ 1/((n:ℝ)-1)) := by
    simpa only [abs_div,abs_of_pos (hd i hi)] using H _ (hRows i hi)
  constructor
  · exact normalized_positive_combination s w d E _ hw
      (fun i hi => (div_le_iff₀ (hd i hi)).mp (H' i hi).1) hD
  · intro hn
    exact normalized_positive_combination s w d E _ hw
      (fun i hi => (div_le_iff₀ (hd i hi)).mp ((H' i hi).2 hn)) hD

#print axioms eventually_uniform_ribbon_bounds
end KiwiLean.Wave50_8
