import KiwiLean.R007.MiddleAccess

/-! # Exact comparison lower bound from the two independent prefix laws -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open KiwiLean.R007.Switch.Low.Twin
open scoped ENNReal NNReal Classical Topology

variable {m n : ℕ} {Q : ℝ}

theorem order_freq (n : ℕ) :
    (orderedProbability n).toReal = pairFreq n (fun u v => codeDominates (u,v)) := by
  have he : (∑ z : atArea n × atArea n, yes (codeDominates z)) = (Nat.card (Ordered n):ℝ) := by
    change _ = (Nat.card {z : atArea n × atArea n // codeDominates z}:ℝ)
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [yes]
  rw [ordered_fraction,←he,Fintype.sum_prod_type,pairFreq]

theorem exact_order (hm : 0 < m) (hm' : (m:ℝ) ≤ temperature n) (hq : 1 ≤ Q)
    (hr : temperature n ≤ Q*m) (ha : access n m Q) :
    price (temperature_pos n) m (margin Q) (window*√(m:ℝ)) / 64 ≤
      (orderedProbability n).toReal := by
  let μ := pairLaw (originalTilt n) m
  let L := lead (temperature n) (margin Q) (window*√(m:ℝ)) m
  let H (u : atArea n) := {y | ready n m Q u.val ∧ (lowWings m u.val,y) ∈ L}
  have hh (y : ArrayPair m) :
      μ.real {x | (x,y) ∈ L} / 8 ≤ freq n (fun u => y ∈ H u) :=
    ha {x | (x,y) ∈ L} (fun _ hx => hx.2.1)
  have hi : Integrable (fun y => freq n (fun u => y ∈ H u)) μ := by
    apply (integrable_const 1).mono' (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (freq_nonneg _),freq,div_le_one (partCount_pos _)]
    apply (sum_le_sum (s:=univ) (fun u _ => yes_le_one _)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,area_count_eq,mul_one]
  have hj := integral_mono ((sections_integrable μ μ
    (fun y => {x | (x,y) ∈ L})).div_const (8:ℝ)) hi hh
  have hz : (∫ y, μ.real {x | (x,y) ∈ L} ∂μ) = (μ.prod μ).real L := by
    have h' := (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).measure_preimage
      (Set.to_countable L).measurableSet.nullMeasurableSet
    have he := congrArg ENNReal.toReal h'
    rw [←measureReal_def,←measureReal_def,real_sections] at he
    exact he
  rw [freq_integral μ H,integral_div,hz] at hj
  have he (u : atArea n) : μ.real (H u) / 8 ≤ freq n (fun v => codeDominates (u,v)) := by
    apply (ha (H u) (fun _ hy => hy.2.2.2)).trans
    apply div_le_div_of_nonneg_right _ (partCount_pos n).le
    apply sum_le_sum
    intro v _
    apply yes_mono
    intro hv
    exact ready_order hm hm' hq hr hv.2.1 hv.1 hv.2.2
  rw [order_freq,pair_int]
  apply le_trans _ (div_le_div_of_nonneg_right
    (sum_le_sum (s:=univ) (fun u _ => he u)) (partCount_pos n).le)
  rw [←sum_div,div_right_comm]
  change (μ.prod μ).real L / 64 ≤ _
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right hj (by norm_num : (0:ℝ) ≤ 8))

theorem exact_lower :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, 0 < m → (m:ℝ) ≤ Rate.available n →
      window*√(m:ℝ) ≤ tol*√(temperature n) →
      ∀ {Q : ℝ}, 1 ≤ Q → temperature n ≤ Q*m → maxSide * temperature n ≤ Q*m →
      price (temperature_pos n) m (margin Q) (window*√(m:ℝ)) / 64 ≤
        (orderedProbability n).toReal := by
  filter_upwards [access_large] with n hn
  intro m hm hm' hw Q hq hr hs
  exact exact_order hm (hm'.trans (Rate.available_le n)) hq hr (hn hm hm' hw hq hs)

#print axioms exact_lower
end KiwiLean.R007.Switch.Low.Middle
