import KiwiLean.R199.RealDichotomy
import KiwiLean.R199.HallObjective
import KiwiLean.R199.LateCounting
import KiwiLean.R199.SignDiscrepancy

/-!
# Sharp real-sign bound and stability above the cube-root threshold

The score is nonnegative, and if small it forces both parts of the
prime discrepancy to be small. For arbitrary signs we explicitly
charge the reciprocal mass up to the cube root and apply the sharp
estimate to the remaining sign.
-/

namespace KiwiLean.R199

open Finset Filter Real
noncomputable section

namespace Upper

def deficit (N : ℕ) (P : Finset ℕ) :=
  (mass (P \ largePrimes N))^2/4 +
  (mass (P \ largePrimes N) - mass (low N (largePrimes N \ P)))^2 +
  mass (high N (largePrimes N \ P))/10

theorem deficit_nonneg (N : ℕ) (P : Finset ℕ) : 0 ≤ deficit N P :=
  add_nonneg (add_nonneg (by positivity) (sq_nonneg _))
    (div_nonneg (mass_nonneg _) (by norm_num))

theorem late_spectrum {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign, Late N (h.negPrimes N) →
      ((h.negative N).card : ℝ) + N * deficit N (h.negPrimes N) ≤ (alpha+ε)*N := by
  filter_upwards [late_count (show 0 < ε/2 by positivity),eventually_gt_atTop 1,
    (tendsto_log_atTop.comp base_grows).eventually (eventually_ge_atTop 800),
    cutoff_log_grows.eventually (eventually_ge_atTop (224/ε))]
    with N count hn big high h late
  have lp := log_pos (cutoff_gt hn)
  have cost : 112/log (cutoff N) ≤ ε/2 := by
    rw [div_le_iff₀ lp]
    linarith [(div_le_iff₀ pos).mp high]
  have estimate : objective N (h.negPrimes N) + deficit N (h.negPrimes N) ≤ alpha + ε/2 := by
    have hc := hall_objective hn ((show (8:ℝ) ≤ 800 by norm_num).trans big)
    have ht := hall_penalty hn big late
    unfold deficit
    simp only [div_eq_mul_inv] at cost hc ht ⊢
    linarith
  linarith [count h late, mul_le_mul_of_nonneg_right estimate (Nat.cast_nonneg N)]

theorem late_upper {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign, Late N (h.negPrimes N) →
      ((h.negative N).card : ℝ) ≤ (alpha+ε)*N := by
  filter_upwards [late_spectrum pos] with N estimate h late
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) (deficit_nonneg _ _))).trans
    (estimate h late)

theorem deficit_small {N : ℕ} (h : Sign) {η : ℝ} (ep : 0 < η) (es : η ≤ 1)
    (small : deficit N (h.negPrimes N) ≤ η^2/400) :
    mass (h.badPrimes (hallSign N) N) ≤ η := by
  let P := h.negPrimes N
  let T := largePrimes N
  have sub : h.badPrimes (hallSign N) N ⊆ (P \ T) ∪ (T \ P) := by
    intro p hp
    obtain ⟨mem, ne⟩ := mem_filter.mp hp
    have a : p ∈ P ↔ h.value p = -1 := h.mem_negPrimes.trans (and_iff_right mem)
    have b : p ∈ T ↔ (hallSign N).value p = -1 := by
      unfold T
      rw [← hallSign_negPrimes,Sign.mem_negPrimes,and_iff_right mem]
    simp only [Finset.mem_union, Finset.mem_sdiff,a,b]
    rcases h.unit p with hc|hc
    · have hd := ((hallSign N).unit p).resolve_left fun e => ne (hc.trans e.symm)
      exact Or.inr ⟨hd,by linarith⟩
    · exact Or.inl ⟨hc, fun e => ne (hc.trans e.symm)⟩
  obtain ⟨decomp, disj⟩ := split N (T \ P)
  have eq : mass (T \ P) = mass (low N (T \ P)) + mass (high N (T \ P)) := by
    rw [← mass_union disj, decomp]
  apply le_trans ((mass_mono sub).trans (PhaseRatios.mass_union_le _ _))
  rw [eq, ← add_assoc]
  exact penalty_gap (mass_nonneg _) (mass_nonneg _) (mass_nonneg _) ep es small

theorem late_stable {η : ℝ} (ep : 0 < η) (es : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ h : Sign, Late N (h.negPrimes N) →
      (alpha-η^2/800)*N ≤ ((h.negative N).card:ℝ) →
      mass (h.badPrimes (hallSign N) N) ≤ η := by
  filter_upwards [late_spectrum (show 0 < η^2/800 by positivity), eventually_gt_atTop 0]
    with N estimate hn h late big
  apply deficit_small h ep es
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast hn)
  linarith [estimate h late]

end Upper

namespace Sign

def early (h : Sign) (N : ℕ) := (h.negPrimes N).filter (fun p : ℕ => p^3 ≤ N)

def truncated (h : Sign) (N : ℕ) := Sign.mark (h.negPrimes N \ h.early N)

theorem truncated_primes (h : Sign) (N : ℕ) :
    (h.truncated N).negPrimes N = h.negPrimes N \ h.early N := by
  ext p
  rw [mem_negPrimes]
  by_cases hp : p ∈ Nat.primesLE N
  · rw [and_iff_right hp, truncated,mark_prime _ (Nat.prime_of_mem_primesLE hp)]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by norm_num) (by assumption)
  · simp [hp, negPrimes]

theorem truncated_late (h : Sign) (N : ℕ) : Upper.Late N ((h.truncated N).negPrimes N) := by
  rw [truncated_primes]
  refine ⟨sdiff_subset.trans (filter_subset _ _), ?_⟩
  intro p hp
  obtain ⟨mem,no⟩ := mem_sdiff.mp hp
  exact lt_of_not_ge fun le => no (mem_filter.mpr ⟨mem, le⟩)

theorem truncate_cost (h : Sign) (N : ℕ) :
    mass (h.badPrimes (h.truncated N) N) ≤ mass (h.early N) := by
  apply mass_mono
  intro p hp
  obtain ⟨mem, ne⟩ := mem_filter.mp hp
  by_contra outside
  apply ne
  have same : h.value p = -1 ↔ (h.truncated N).value p = -1 := by
    have a := (h.mem_negPrimes (p := p)).trans (and_iff_right mem)
    have b := ((h.truncated N).mem_negPrimes (p := p)).trans (and_iff_right mem)
    rw [truncated_primes,Finset.mem_sdiff,and_iff_left outside] at b
    exact a.symm.trans b
  rcases h.unit p with he|he
  · have no : (h.truncated N).value p ≠ -1 := fun e => by linarith [same.mpr e]
    exact he.trans (((h.truncated N).unit p).resolve_right no).symm
  · exact he.trans (same.mp he).symm

theorem truncate_size (h : Sign) (N : ℕ) :
    ((h.negative N).card:ℝ) ≤ ((h.truncated N).negative N).card + N*mass (h.early N) :=
  (size_diff _ _).trans (add_le_add_right ((h.neg_sdiff_bound _ N).trans
    (mul_le_mul_of_nonneg_left (h.truncate_cost N) (Nat.cast_nonneg N))) _)

end Sign

end
end KiwiLean.R199
