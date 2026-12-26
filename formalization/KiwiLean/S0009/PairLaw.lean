import KiwiLean.S0009.TwinPrice

/-! The two-point trace chain. The total number of visits to a
pair of sites has a geometric tail under killing. A stopped change
of drift costs, at most, the inverse crossing factor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

lemma Coin.chain_real {P : Coin} {A : Set Word} (h : Stop A) {B : Word → Set Word}
    {r : ℝ} (rn : 0 ≤ r) (s : ∀ w ∈ A, Stop (B w))
    (p : ∀ w ∈ A, P.law.real (B w) ≤ r) :
    P.law.real (chain A B) ≤ P.law.real A * r := by
  have E (w : Word) (q : w ∈ A) : P.law (B w) ≤ ENNReal.ofReal r :=
    (ofReal_measureReal (P.finite (s w q))).symm.trans_le (ENNReal.ofReal_le_ofReal (p w q))
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal rn] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (P.finite h) ENNReal.ofReal_ne_top)
      (P.chain_le h B E)

lemma shifted_pair {a b : ℤ} {w : Word} (q : w ∈ Tick {a,b} 1) :
    shifted {a,b} (tip w) = {0,b-a} ∨ shifted {a,b} (tip w) = {0,-(b-a)} := by
  rcases (tick_pos q).2 with e|e
  · left
    ext z
    simp only [shifted,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
    omega
  right
  change tip w = b at e
  ext z
  simp only [shifted,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  omega

namespace Tilt
variable (V : Tilt)

def retain (z : ℤ) := 1-V.speed/(1+V.corr z)

@[simp] lemma retain_neg (z : ℤ) : V.retain (-z) = V.retain z := by simp [retain]

lemma retain_nn (z : ℤ) : 0 ≤ V.retain z := by
  have C := V.corr_pos z
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [V.speed_lt]))

lemma pair_returns {z : ℤ} (e : z ≠ 0) (n : ℕ) :
    V.killed.law.real (Tick {0,z} n) ≤ V.retain z ^ n := by
  induction n generalizing z with
  | zero => simp [measureReal_def]
  | succ n ih =>
    rw [Nat.add_comm n,tick_chain,pow_add,pow_one]
    apply (Coin.chain_real (tick_stop _ _) (pow_nonneg (V.retain_nn z) n)
      (fun _ _ => tick_stop _ _) ?_).trans
    · rw [V.twin_total e,retain]
    intro w q
    rcases shifted_pair q with h|h
    · rw [h,sub_zero]
      exact ih e
    rw [h,sub_zero,←V.retain_neg]
    exact ih (neg_ne_zero.mpr e)

lemma shift_mass {A : Set Word} (h : Stop A) {z : ℤ} (q : ∀ w ∈ A, tip w ≤ z.natAbs) :
    V.corr z * V.drift.law.real A ≤ V.killed.law.real A := by
  have L : ENNReal.ofReal (V.corr z) * V.drift.law A ≤ V.killed.law A := by
    rw [Coin.full,Coin.full,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro w
    have H : V.corr z ≤ V.r ^ tip w := by
      rw [corr,←zpow_natCast]
      exact zpow_le_zpow_right_of_le_one₀ V.rp V.ru.le (q _ w.property)
    rw [ticket,ENNReal.ofReal_mul (zpow_nonneg V.rp.le _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal H) _
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (V.corr_pos _).le]
    using ENNReal.toReal_mono (V.killed.finite h) L

lemma drift_pair_returns {z : ℤ} (e : z ≠ 0) (n : ℕ) :
    V.drift.law.real (Tick {0,z} n) ≤ V.retain z ^ n / V.corr z := by
  rw [le_div_iff₀ (V.corr_pos z),mul_comm]
  apply le_trans _ (V.pair_returns e n)
  apply V.shift_mass (tick_stop _ _)
  intro w h
  rcases h.2 with rfl|q
  · simp
  simp only [mem_insert_iff,mem_singleton_iff] at q
  omega

end Tilt
end KiwiLean.S0009
