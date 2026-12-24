import KiwiLean.R552.RectangularError
import KiwiLean.R552.CompletionRatios

/-!
# Vacancy profile of an almost-complete rectangular graph

The parameter filter may range over all retained exposure patterns
at once. The only hypotheses are geometric size and missing-degree
bounds, not a local count approximation or existence of a matching.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Nat Topology
namespace KiwiLean.R552.Profile.Near

variable {γ : Type*} {L : Filter γ} {d m r : γ → ℕ} {l : ℕ}

lemma eventually_large (hd : Tendsto d L atTop)
    (hm : Tendsto (fun n => (m n : ℝ) / d n) L (𝓝 1))
    (hr : Tendsto (fun n => (r n : ℝ) / d n) L (𝓝 0)) (j : ℕ) :
    ∀ᶠ n in L, 3 * (r n + j + 1) < m n := by
  have hj : Tendsto (fun n => (j+1 : ℝ) / d n) L (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
  have he : Tendsto (fun n => (3 : ℝ) * ((r n : ℝ) / d n + (j+1 : ℝ) / d n)) L (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hr.add hj).const_mul 3
  filter_upwards [he.eventually_lt hm zero_lt_one,hd.eventually (eventually_gt_atTop 0)]
    with n hn hdn
  rw [← add_div,← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity),← add_assoc] at hn
  exact_mod_cast hn

variable {A B : γ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (G : ∀ n, SimpleGraph (A n ⊕ B n)) (hd : Tendsto d L atTop)
    (hm : Tendsto (fun n => (Fintype.card (A n) : ℝ) / d n) L (𝓝 1))
    (hr : Tendsto (fun n => (r n : ℝ) / d n) L (𝓝 0))
    (hG : ∀ᶠ n in L, Near (G n) (r n) ∧ Fintype.card (B n) = Fintype.card (A n) + l)
include hd hm hr hG

theorem marked_steps :
    MarkedSteps L (fun n => Fintype.card (A n)) l (fun n => count (G n)) := by
  intro j
  have hv := eventually_large hd hm hr j
  have he : Tendsto (fun n => (r n : ℝ) / Fintype.card (A n)) L (𝓝 0) := by
    have hu := hr.div hm one_ne_zero
    rw [zero_div] at hu
    refine hu.congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    exact div_div_div_cancel_right₀ (by positivity : (d n : ℝ) ≠ 0) _ _
  refine ⟨fun n => error (G n) j,?_,?_⟩
  · have ht := he.const_mul (2 * ((j+1 : ℝ) * (j+1+l : ℝ)))
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [hG,hv] with n hn hvn
      exact (hn.1.finite_ratio hn.2 hvn).2.1
    · filter_upwards [hG,hv] with n hn hvn
      exact (hn.1.finite_ratio hn.2 hvn).2.2
  · filter_upwards [hG,hv] with n hn hvn
    exact (hn.1.finite_ratio hn.2 hvn).1

theorem saturated_eventually : ∀ᶠ n in L, 0 < count (G n) 0 := by
  filter_upwards [hG,eventually_large hd hm hr 0] with n hn hvn
  exact count_zero hn.1 (by omega) (by rw [hn.2]; omega)

/-- ABSOLUTE (3), with the scale d^j moved to the left. -/
theorem rectangular_limit (j : ℕ) :
    Tendsto (fun n => (count (G n) j : ℝ) / count (G n) 0 / (d n : ℝ)^j)
      L (𝓝 ((l ! : ℝ) / ((j ! : ℝ) * ((j+l)! : ℝ)))) := by
  have hs := localEntry_limit hd hm (saturated_eventually G hd hm hr hG)
    (marked_steps G hd hm hr hG) j
  have hpos : (l ! : ℝ) ≠ 0 := by positivity
  simpa only [site,localEntry,div_mul_cancel₀ _ hpos,mul_comm _ (l ! : ℝ),← div_eq_mul_inv]
    using hs.mul_const (l ! : ℝ)

#print axioms marked_steps
#print axioms rectangular_limit
end KiwiLean.R552.Profile.Near
