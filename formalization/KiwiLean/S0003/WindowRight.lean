import KiwiLean.S0003.Fluctuation

/-! Continuum late coverage by a net, at the exact centering scale.
The multiplicative error in the singleton decay exponent costs only
a constant prefactor and a factor two in the tail exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Real MeasureTheory
namespace Tail

variable {α Ω M : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ → M}
  {a r A t ρ : ℝ} {d : ℕ}

lemma singleton_budget {b ε D K : ℝ} (t0 : 0 ≤ t) (e : ε ≤ 1/2)
    (loss : ε*b ≤ D) (k : 0 ≤ K) :
    K * exp (-((b+t)*(1-ε))) ≤ K * exp D * exp (-b) * exp (-(t/2)) := by
  rw [mul_assoc, mul_assoc K, ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ k
  rw [exp_le_exp]
  nlinarith

theorem right_of_net (strict : Bool) (ha : 0 < a) (ht : 0 < t)
    (hb : 0 ≤ center d A r) {s : Finset α} (z : α → M)
    (net : ∀ y : M, ∃ i ∈ s, dist y (z i)+ρ < r)
    {ε D K H : ℝ} (e : ε ≤ 1/2) (loss : ε * center d A r ≤ D)
    (k : 0 ≤ K) (size : (s.card : ℝ) ≤ H * exp (center d A r))
    (single : ∀ i ∈ s, P.real (vacancy X ((center d A r + t)/a) ρ (z i)) ≤
      K * exp (-((center d A r + t)*(1-ε)))) :
    P.real {w | t < fluctuation d A X r a strict w} ≤ H * K * exp D * exp (-(t/2)) := by
  let b := center d A r
  let u := (b+t)/a
  let V (i) := vacancy X u ρ (z i)
  have incl : {w | t < fluctuation d A X r a strict w} ⊆ ⋃ i ∈ s, V i := by
    intro w hw
    by_contra hn
    have no : w ∈ noneHit V s := fun i hi e => hn (mem_biUnion hi e)
    have h0 : 0 ≤ u := div_nonneg (add_nonneg hb ht.le) ha.le
    have hu : u ∈ times X r strict w := ⟨h0, covered_lower X u r ρ strict s z net no⟩
    have hle : sInf (times X r strict w) ≤ (b+t)/a :=
      csInf_le ⟨0,fun _ e => e.1⟩ hu
    rw [le_div_iff₀ ha] at hle
    change t < a * sInf (times X r strict w) - b at hw
    linarith
  refine ((measureReal_mono incl (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)).trans ?_
  have step (i) (hi : i ∈ s) :
      P.real (V i) ≤ K * exp D * exp (-b) * exp (-(t/2)) :=
    (single i hi).trans (singleton_budget ht.le e loss k)
  apply (Finset.sum_le_sum step).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans (le_of_eq ?_)
  change H * exp b * (K * exp D * exp (-b) * exp (-(t/2))) = _
  rw [exp_neg b]
  field_simp

end Tail
end KiwiLean.S0003
