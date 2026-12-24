import KiwiLean.R007.PrefixSlope

/-! # The single-partition upper transfer to an unconditioned pair of low arrays

The high part contributes one common slope. Its exact-area tail
estimate holds simultaneously for every smaller cut. The remaining
low event is observed under the original independent geometric law.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset Pressure
open scoped ENNReal Classical Topology

def cost := 4*momentCost+1
theorem cost_pos : 0 < cost := by unfold cost; linarith [momentCost_nonneg]

theorem slope_tail {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/2) :
    (∑ u : atArea n, yes (cost*a < slope u m)) ≤
      C * partCount n * exp (-(a^2*m)) := by
  let L := a*m*(cost*a)
  have he (u : atArea n) : yes (cost*a < slope u m)*exp L ≤ exp (a*m*slope u m) := by
    by_cases h' : cost*a < slope u m
    · rw [yes_true h',one_mul,exp_le_exp]
      exact mul_le_mul_of_nonneg_left h'.le (by positivity)
    rw [yes_false h',zero_mul]
    exact (exp_pos _).le
  apply le_of_mul_le_mul_right _ (exp_pos L)
  rw [sum_mul]
  apply ((sum_le_sum (s:=univ) (fun u _ => he u)).trans
    (slope_mgf hc h m hm (show |a| ≤ 1/2 by rwa [abs_of_nonneg ha]))).trans_eq
  rw [mul_assoc _ (exp _) (exp _),← exp_add]
  unfold L cost
  ring_nf

def lowSurvival (M : ℝ) (m H : ℕ) (δ : ℝ) : Set (ArrayPair m) :=
  {v | ∀ k ≤ H, -δ * √(k:ℝ) ≤ lowGap M v k}

theorem conjugate_to_low {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (m H : ℕ) (hm : 0 < m) (hh : H ≤ m) {a δ : ℝ} (ha : 0 ≤ a)
    (hu : a ≤ 1/2) (hd : cost*a*√(H:ℝ) ≤ δ) :
    (conjugateProbability n).toReal ≤
      fraction n (fun u => lowWings m u ∈ lowSurvival (temperature n) m H δ) +
        C * exp (-(a^2*m)) := by
  let E := lowSurvival (temperature n) m H δ
  let P (u : atArea n) := gapTests (fun _ => 0) u.val
  have hw (u : atArea n) (h' : P u) (k : ℕ) : 0 ≤ gap u k := by
    let x := u.val.counts
    have he (v : Fin u.val.d → ℕ) : cappedMass (min k u.val.d) v = cappedMass k v := by
      unfold cappedMass
      apply sum_congr rfl
      intro i _
      rw [min_assoc,min_eq_right (show i.val+1 ≤ u.val.d from i.isLt)]
    have hb : cappedMass k x.1 ≤ cappedMass k x.2 := by
      simpa only [he,Nat.add_zero] using h' (min k u.val.d) (min_le_right ..)
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hb)) (temperature_pos n).le
  have hz (u : atArea n) : yes (P u) ≤
      yes (lowWings m u.val ∈ E) + yes (cost*a < slope u m) := by
    by_cases he : cost*a < slope u m
    · rw [yes_true he]
      exact (yes_le_one _).trans (le_add_of_nonneg_left (yes_nonneg _))
    apply le_add_of_le_of_nonneg _ (yes_nonneg _)
    apply yes_mono
    intro hp k hk
    have hs := hw u hp k
    rw [gap_split u (hk.trans hh)] at hs
    have hi : (k:ℝ)*slope u m ≤ δ * √(k:ℝ) := by
      have hh' := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hk))
        (mul_nonneg cost_pos.le ha)).trans hd
      apply (mul_le_mul_of_nonneg_left (le_of_not_gt he) (Nat.cast_nonneg k)).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right hh' (Real.sqrt_nonneg _))
      rw [mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _),mul_comm]
    linarith
  have he : (∑ u, yes (P u)) = (Nat.card {u // P u}:ℝ) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [yes]
  rw [conjugate_conditional_probability (originalTilt n),conditional_cuts,
    div_le_iff₀ (partCount_pos n),← he,add_mul,fraction,div_mul_cancel₀ _ (partCount_pos n).ne']
  apply (sum_le_sum (s:=univ) (fun u _ => hz u)).trans
  rw [sum_add_distrib,mul_right_comm C]
  exact add_le_add le_rfl (slope_tail hc h m hm ha hu)

theorem low_survival_transfer :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ m H : ℕ,
      0 < m → (m:ℝ) ≤ sideCut * temperature n / 2 → H ≤ m →
      ∀ a δ : ℝ, 0 ≤ a → a ≤ 1/2 → cost*a*√(H:ℝ) ≤ δ →
      (conjugateProbability n).toReal ≤ B *
        ((pairLaw (originalTilt n) m).real (lowSurvival (temperature n) m H δ) +
          shortCost n + exp (-(a^2*m))) := by
  obtain ⟨C,hc,h⟩ := partition_price
  obtain ⟨D,hd,h'⟩ := low_array_transfer
  refine ⟨max C D,lt_max_of_lt_left hc,?_⟩
  filter_upwards [h,h'] with n hn hn'
  intro m H hm hM hh a δ ha hu hδ
  apply (conjugate_to_low hc hn m H hm hh ha hu hδ).trans
  rw [mul_add]
  refine add_le_add ((hn' m hM _).trans ?_)
    (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (add_nonneg measureReal_nonneg
    (mul_nonneg (scale_pos_of_integer _).le (exp_pos _).le))

#print axioms low_survival_transfer
end KiwiLean.R007.Switch.Low
