import KiwiLean.S0003.WindowRight

/-! A decaying singleton estimate on a covering net also proves
almost sure finiteness of the first passage time. No measurability of
the infimum or of the continuum coverage event is needed here. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Tail
open Set Filter Real MeasureTheory
open scoped Topology

variable {α Ω M : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ → M}
  {a r A ρ : ℝ} {d : ℕ}

theorem finite_of_net (strict : Bool) (ha : 0 < a) (hb : 0 ≤ center d A r)
    {s : Finset α} (z : α → M) (net : ∀ y : M, ∃ i ∈ s, dist y (z i)+ρ < r)
    {ε D K H : ℝ} (e : ε ≤ 1/2) (loss : ε * center d A r ≤ D)
    (k : 0 ≤ K) (size : (s.card : ℝ) ≤ H * exp (center d A r))
    (single : ∀ t > 0, ∀ i ∈ s, P.real (vacancy X ((center d A r + t)/a) ρ (z i)) ≤
      K * exp (-((center d A r + t)*(1-ε)))) :
    ∀ᵐ w ∂P, (times X r strict w).Nonempty := by
  let B := {w | ¬ (times X r strict w).Nonempty}
  have T : Tendsto (fun t : ℝ => H * K * exp D * exp (-(t/2))) atTop (𝓝 0) := by
    have q := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul (H * K * exp D)
    rw [mul_zero] at q
    exact q
  rw [ae_iff]
  change P B = 0
  apply (measureReal_eq_zero_iff (measure_ne_top P B)).mp
  refine le_antisymm (ge_of_tendsto T ?_) measureReal_nonneg
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  let b := center d A r
  let u := (b+t)/a
  let V (i) := vacancy X u ρ (z i)
  have incl : B ⊆ ⋃ i ∈ s, V i := by
    intro w hw
    by_contra hn
    have no : w ∈ noneHit V s := fun i hi e' => hn (mem_biUnion hi e')
    exact hw ⟨u,div_nonneg (add_nonneg hb ht.le) ha.le,covered_lower X u r ρ strict s z net no⟩
  refine ((measureReal_mono incl (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)).trans ?_
  have step (i) (hi : i ∈ s) :
      P.real (V i) ≤ K * exp D * exp (-b) * exp (-(t/2)) :=
    (single t ht i hi).trans (singleton_budget ht.le e loss k)
  apply (Finset.sum_le_sum step).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans (le_of_eq ?_)
  change H * exp b * (K * exp D * exp (-b) * exp (-(t/2))) = _
  rw [exp_neg b]
  field_simp

end KiwiLean.S0003.Tail
