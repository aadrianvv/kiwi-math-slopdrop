import KiwiLean.R007.ReserveTransfer
import KiwiLean.R007.MiddleReserve

/-! # Total-area-only transfer from the geometric prefix to true-size partitions.

This adapts the proof of R007/ReserveTransfer.lean; the new part is that the accepted prefix need not satisfy *either* separate wing charge restriction. The only required property there is its centered net area. The ordinary (unselected) tail estimate is unchanged. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Sharp
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

def netStarts (n m : ℕ) (R x : ℝ) : Set (ArrayPair m) :=
  fullCuts m (2*x) ∩ {v | |Middle.net (temperature n) v| ≤ 2*R*√(m:ℝ)}

def netStartPrice (n m : ℕ) (R x : ℝ) :=
  (pairLaw (originalTilt n) m).real (netStarts n m R x)

theorem net_start_nonneg (n m : ℕ) (R x : ℝ) : 0 ≤ netStartPrice n m R x := measureReal_nonneg

private theorem net_arith {f g S e t u : ℝ} (hs : 0 < S) (hf : reservePrice ≤ S*f)
    (hg : f ≤ g + e + t) (he : S*e ≤ reservePrice/4) (ht : S*t ≤ reservePrice/4)
    (hu : S*u ≤ reservePrice/4) : f/4 ≤ g-u := by
  apply le_of_mul_le_mul_left _ hs
  nlinarith only [hf,mul_le_mul_of_nonneg_left hg hs.le,he,ht,hu]

set_option maxHeartbeats 600000 in
theorem net_transfer :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, 0 < m → (m:ℝ) ≤ Rate.available n →
      ∀ {R x : ℝ}, 0 < R → R*√(m:ℝ) ≤ tol*√(temperature n) →
        (pairLaw (originalTilt n) m).real (typical (temperature_pos n) m R)ᶜ ≤ tol →
        2 ≤ x → maxSide * temperature n ≤ x → 2*x ≤ originalScale n →
        netStartPrice n m R x * (x / (128*(amp*originalScale n))) ≤ fraction n (gapTests id) := by
  filter_upwards [reserve_large,side_large,stock_cover,stock_large.eventually Middle.net_price,
    stock_large.eventually (eventually_gt_atTop (0:ℕ))] with n hn hs hc ht hp
  intro m hm hm' R x hr hr' hu hx hx' hxx
  let q := originalTilt n
  let A := amp * originalScale n
  have ha : 0 < A := mul_pos amp_pos (scale_pos_of_integer _)
  have hA : 2*x ≤ A := hxx.trans (le_mul_of_one_le_left (scale_pos_of_integer _).le amp_one)
  have hx0 : 0 < x := by linarith
  have hU := net_start_nonneg n m R x
  let B := netStartPrice n m R x * (x/(64*A))
  have hb : 0 ≤ B := by unfold B; positivity
  apply le_trans (b := B/2) (le_of_eq (by unfold B A; ring))
  apply lower_mixture _ hb reserve_pos hn
  intro d hd
  obtain ⟨hl,hh⟩ := hs d hd
  have hfit := stock_fit hm'
  have hf : m+2*stock n ≤ d := by exact_mod_cast hfit.trans hl.le
  have ht' : ((m+2*stock n:ℕ):ℝ) ≤ temperature n :=
    hfit.trans (mul_le_of_le_one_left (temperature_pos _).le cut_le_one)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ d by omega)
  have hw : 2*stock n ≤ w := by omega
  have hw' : (w:ℝ) ≤ maxSide * temperature n :=
    (show (w:ℝ) ≤ ((m+w:ℕ):ℝ) by exact_mod_cast Nat.le_add_left _ _).trans hh
  let f := (pairLaw q (m+w)).real (sizeFiber n (m+w))
  have hpay (u : ArrayPair m) (h : u ∈ netStarts n m R x) :
      f/4 * (x/(16*A)) ≤ (tailPairLaw q m w).real
        (finishes n u w ∩ joint (highStep m) x) := by
    apply le_trans _ (joint_price (temperature_pos n) hp hw ht' ha n u hx hA)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact net_arith (scale_pos_of_integer n) hd
      (ht (temperature_pos n) hm hw ht' hr n u h.2)
      (smooth_loss hc hr') (charge_loss hc hu) (energy_loss hc hw')
  apply le_trans _ (sufficient_side q n (hh.trans hx') (fun _ h => h.1) hpay)
  change B * f ≤ netStartPrice n m R x * (f/4 * (x/(16*A)))
  unfold B
  exact le_of_eq (by ring)

#print axioms net_transfer
end KiwiLean.R007.Switch.Low.Sharp

