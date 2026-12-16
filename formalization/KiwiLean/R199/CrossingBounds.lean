import KiwiLean.R199.CrossingExtension

/-!
# Uniform estimates between a crossing and its square
-/

namespace KiwiLean.R199.Crossing

open Finset Filter Real Mertens
noncomputable section

theorem scaled_order {y t : ℝ} (hy : 1 < y) (lo : 1 ≤ t) (hi : t ≤ 2) :
    y ≤ scale y t ∧ scale y t ≤ y*y := by
  have lg := log_pos hy
  have yp := zero_lt_one.trans hy
  constructor
  · exact (log_le_iff_le_exp yp).mp (le_mul_of_one_le_right lg.le lo)
  · apply (le_log_iff_exp_le (by positivity)).mp
    rw [log_mul yp.ne' yp.ne']
    linarith [mul_le_mul_of_nonneg_left hi lg.le]

private theorem residual_cost (h : Sign) {y X δ : ℝ} (yp : 0 < y)
    (xp : 0 < X) (dp : 0 < δ) (bound : X ≤ y*y)
    (few : ((Nat.primesLE ⌊X⌋₊).card:ℝ) ≤ δ*X)
    (cross : |2*mass (h.negPrimes ⌊y⌋₊)-1| ≤ δ)
    (size : mass (outside h y X) ≤ 2) :
    let k := Sign.mark (h.negPrimes ⌊y⌋₊);
    -6*δ ≤ k.avg X - h.avg X ∧ k.avg X - h.avg X ≤ 2*mass (outside h y X) := by
  intro k
  let P := h.negPrimes ⌊y⌋₊
  let Q := outside h y X
  have pr : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have term (p : ℕ) (hp : p ∈ Q) :
      -δ*(p:ℝ)⁻¹ - 1/X ≤ (p:ℝ)⁻¹*k.avg (X/p) ∧
        (p:ℝ)⁻¹*k.avg (X/p) ≤ (p:ℝ)⁻¹ := by
    have pp := yp.trans (mem_filter.mp hp).2
    have pp' := div_pos xp pp
    have lower : -δ - 1/(X/p) ≤ k.avg (X/p) := by
      have sub : mass (initial P (X/p)) ≤ mass P := mass_mono (filter_subset _ _)
      refine le_trans ?_ (basic pr pp').1
      unfold I₁
      linarith [(abs_le.mp cross).2]
    have eq : (p:ℝ)⁻¹ * (-δ-1/(X/p)) = -δ*(p:ℝ)⁻¹ - 1/X := by field_simp
    exact ⟨eq.ge.trans (mul_le_mul_of_nonneg_left lower (by positivity)),
      mul_le_of_le_one_right (by positivity) (abs_le.mp (k.avg_abs_le_one pp')).2⟩
  have low := sum_le_sum fun p hp => (term p hp).1
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at low
  have upper := sum_le_sum fun p hp => (term p hp).2
  have cap : (Q.card:ℝ) ≤ δ*X :=
    (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))).trans few
  have err : (Q.card:ℝ)*(1/X) ≤ δ := by rw [← mul_div_assoc,mul_one];exact (div_le_iff₀ xp).mpr cap
  have massCost := mul_le_mul_of_nonneg_left size dp.le
  rw [extend h yp xp bound]
  unfold mass at massCost ⊢
  constructor <;> linarith

theorem extension_range {ε : ℝ} (ep : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ y : ℝ in atTop, ∀ h : Sign,
      (∀ p ∈ h.negPrimes ⌊y⌋₊, R ≤ p) →
      |2*mass (h.negPrimes ⌊y⌋₊) - 1| ≤ 2/y → ∀ t : ℝ, 1 ≤ t → t ≤ 2 →
      let X := scale y t;
      let P := h.negPrimes ⌊y⌋₊;
      -2*log t - ε ≤ h.avg X ∧
      -2*log t + I₂ P X/2 - I₃ P X/6 - ε ≤ h.avg X ∧
      h.avg X ≤ I₂ P X/2 + ε := by
  let δ := min (ε/20) (1/100)
  have dp : 0 < δ := by unfold δ; positivity
  have de : δ ≤ ε/20 := min_le_left _ _
  have ds : δ ≤ 1/100 := min_le_right _ _
  obtain ⟨R,one,lower⟩ := third dp
  obtain ⟨M, few⟩ := eventually_atTop.mp (few_real dp)
  refine ⟨R, one, ?_⟩
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (2/δ),eventually_ge_atTop M,
    eventually_ge_atTop R,tendsto_log_atTop.eventually (eventually_ge_atTop (8/δ))]
    with y hy big ym yr huge h above crossing t lo hi
  let X := scale y t
  let P := h.negPrimes ⌊y⌋₊
  have yp := zero_lt_one.trans hy
  have ⟨xy, xx⟩ := scaled_order hy lo hi
  have xp : 0 < X := yp.trans_le xy
  have inv : 2/y ≤ δ := (div_le_iff₀ yp).mpr (by linarith [(div_le_iff₀ dp).mp big])
  have err : 8/log y ≤ δ := (div_le_iff₀ (log_pos hy)).mpr
    (by linarith [(div_le_iff₀ dp).mp huge])
  have oneX : 1/X ≤ δ := (div_le_iff₀ xp).mpr
    (by linarith [(div_le_iff₀ dp).mp big,mul_le_mul_of_nonneg_left xy dp.le])
  have cross := crossing.trans inv
  have stop := abs_le.mp cross
  have size : mass P ≤ 1 := by unfold P; linarith
  have eq : log X / log y = t := by
    rw [show X = exp (log y*t) from rfl,log_exp,mul_div_cancel_left₀ _ (log_pos hy).ne']
  have m := (abs_le.mp (harmonic hy xy)).2
  rw [eq] at m
  have mark : outside h y X ⊆ primes y X := fun _ hp => (mem_outside.mp hp).1
  have massQ : mass (outside h y X) ≤ log t + δ := by linarith [mass_mono mark]
  have bounded : mass (outside h y X) ≤ 2 := by
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le lo)]
  have q := few X (ym.trans xy)
  have cost := residual_cost h yp xp dp xx q cross bounded
  have pr : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have full : initial P X = P := by
    apply filter_true_of_mem
    intro p hp
    exact ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE (mem_filter.mp hp).1)).trans
      (Nat.floor_le yp.le)).trans xy
  have i : I₁ P X = 2*mass P := by rw [I₁,full]
  have f : 2*((Nat.primesLE ⌊X⌋₊).card:ℝ)/X ≤ 2*δ := (div_le_iff₀ xp).mpr (by linarith)
  have start := basic pr xp
  have mid := lower P pr above size X (yr.trans xy)
  dsimp only
  constructor
  · linarith [start.1,cost.2]
  constructor
  · linarith [cost.2]
  · linarith [start.2,cost.1]

end
end KiwiLean.R199.Crossing
