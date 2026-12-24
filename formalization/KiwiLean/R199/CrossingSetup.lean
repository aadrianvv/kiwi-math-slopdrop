import KiwiLean.R199.CrossingAverage
import KiwiLean.R199.CrossingPairLimit
import KiwiLean.R199.CrossingTriangle
import KiwiLean.R199.CrossingLoss

/-!
# Common uniform estimates at a reciprocal-mass crossing
-/

namespace KiwiLean.R199.Crossing

open Real Filter Finset MeasureTheory
noncomputable section

def marks (h : Sign) (y : ℝ) := h.negPrimes ⌊y⌋₊
def mag (h : Sign) (y t : ℝ) := |h.avg (scale y t)|

theorem marks_sub (h : Sign) (y : ℝ) : marks h y ⊆ Nat.primesLE ⌊y⌋₊ := filter_subset _ _

theorem marks_prime (h : Sign) (y : ℝ) : ∀ p ∈ marks h y, p.Prime :=
  fun _ hp => Nat.prime_of_mem_primesLE (marks_sub h y hp)

theorem mag_int {y : ℝ} (hy : 1 < y) (h : Sign) {u v : ℝ} (up : 0 ≤ u) (vp : 0 ≤ v) :
    IntervalIntegrable (mag h y) volume u v :=
  ((h.scaled_integrable hy up).symm.trans (h.scaled_integrable hy vp)).abs

private theorem mag_eq {y : ℝ} (hy : 1 < y) (h : Sign) :
    (∫ t in 0..1, mag h y t) = ∫ t in 0..1, |(Sign.mark (marks h y)).avg (scale y t)| := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ty := (scale_inc hy ht.2).trans_eq (scale_one (zero_lt_one.trans hy))
  unfold mag Sign.avg
  congr 2
  apply sum_congr rfl
  intro n hn
  have m := mem_Icc.mp hn
  exact same_below h y m.1 ((Nat.cast_le.mpr m.2).trans ((Nat.floor_le (scale_pos _ _).le).trans ty))

structure Sample (h : Sign) (y e : ℝ) : Prop where
  hy : 1 < y
  ep : 0 < e
  es : e ≤ 1/100
  cross : |2*mass (marks h y)-1| ≤ e
  small : 8/log (scale y a) ≤ e
  range : ∀ t : ℝ, 1 ≤ t → t ≤ 2 →
    let X := scale y t;
    let P := marks h y;
    -2*log t - e ≤ h.avg X ∧
    -2*log t + I₂ P X/2 - I₃ P X/6 - e ≤ h.avg X ∧
    h.avg X ≤ I₂ P X/2 + e
  pre :
    let E := ∫ t in 0..1, mag h y t;
    let q := tau (marks h y) y;
    let l := lam (marks h y) y;
    (q ≤ 3/10 → E ≤ 2*(1-a)-a*q^2/2-l/12+e) ∧
    (q ≤ 2*log 2-1 → E ≤ 2*(1-a)-a*q^2/2-l/20+e) ∧
    (2*log 2-1 ≤ q → E ≤ 1-(2*a-1)*exp (q/2)+e)

theorem sample_exists {e : ℝ} (ep : 0 < e) (es : e ≤ 1/100) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ y : ℝ in atTop, ∀ h : Sign,
      (∀ p ∈ h.negPrimes ⌊y⌋₊, R ≤ (p:ℝ)) →
      |2*mass (h.negPrimes ⌊y⌋₊)-1| ≤ 2/y → Sample h y e := by
  obtain ⟨R,one,range⟩ := extension_range ep
  refine ⟨R,one,?_⟩
  have m := (tendsto_log_atTop.atTop_mul_const a_pos).const_div_atTop (8:ℝ)
  filter_upwards [range,eventually_gt_atTop (1:ℝ),preaverage e ep,preaverage_mid e ep,
    eventually_ge_atTop (2/e),m.eventually (ge_mem_nhds ep)] with y bound hy pre mid big small h hp hm
  have yp := zero_lt_one.trans hy
  have cross := hm.trans ((div_le_iff₀ yp).mpr (show 2 ≤ e*y by linarith [(div_le_iff₀ ep).mp big]))
  refine ⟨hy,ep,es,cross,?_,bound h hp hm,?_⟩
  · rw [scale,log_exp];exact small
  · dsimp only
    rw [mag_eq hy]
    have q := pre (marks h y) (marks_sub h y) hm
    exact ⟨q.1,mid (marks h y) (marks_sub h y) hm,q.2.2⟩

namespace Sample
variable {h : Sign} {y e : ℝ}

theorem size (s : Sample h y e) : 2*mass (marks h y) ≤ 1+e := by linarith [(abs_le.mp s.cross).2]

theorem upper_guard (s : Sample h y e) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 2) :
    h.avg (scale y t) ≤ 1/2+3*e := by
  have bound := (s.range t lo hi).2.2
  have le := I₂_cap (marks_prime h y) (scale y t)
  have size := s.size
  have sq := sq_le_sq₀ (by linarith [mass_nonneg (marks h y)] : 0 ≤ 2*mass (marks h y))
    (by linarith [s.ep] : 0 ≤ 1+e)
  nlinarith [sq.mpr size,s.ep,s.es]

theorem mag_early (s : Sample h y e) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ c) :
    mag h y t ≤ 0.645 + 3*e := by
  have hi' := hi.trans ((c_b.trans b_two).le)
  apply abs_le.mpr
  constructor
  · linarith [(s.range t lo hi').1,s.ep,log_le_log (zero_lt_one.trans_le lo) hi,log_c]
  · linarith [s.upper_guard lo hi']

end Sample

end
end KiwiLean.R199.Crossing
