import KiwiLean.R552.FixedWindow
import KiwiLean.R552.WeightedRigidity

/-!
# Unconditional solution in each fixed block-count and end window

For fixed q>0 and s≥0, sufficiently large degree guarantees strict
comparison at qd−s for every regular non-block graph. The threshold
in this theorem may depend on q and s; uniformity is a separate step.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace KiwiLean.R552

theorem fixed_window_rigidity {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, DecidableEq (W n)] {q s : ℕ} [NeZero q] {d : ℕ → ℕ}
    (H : ∀ n, SimpleGraph (W n)) [∀ n, DecidableRel (H n).Adj]
    (hd : Tendsto d atTop atTop)
    (hreg : ∀ᶠ n in atTop, (H n).IsRegularOfDegree (d n))
    (hord : ∀ n, Fintype.card (W n) = 2*q*d n)
    (hv : ∀ᶠ n in atTop, matchingCount (blockGraph q (d n)) (q*d n-s) ≤
      matchingCount (H n) (q*d n-s)) :
    ∀ᶠ n in atTop, IsBlockUnion (H n) q (d n) := by
  have hb := fixed_defect_bounded H hd (Eventually.of_forall hord) hv
  obtain ⟨τ,x,ht,he⟩ := exists_vanishing_mesoscopic_energy H (NeZero.pos q) d hd hreg hord hb
  have hw := Switch.trace_from_energy H hd hreg (Eventually.of_forall hord) ht he
  have hv' := fixed_defect_gap_of_ratio H hd hreg hord hw hv
  refine weighted_rigidity (q := fun _ => q) (s := fun _ => s)
    (z := fun n => q * (d n:ℝ)) H (Eventually.of_forall fun _ => NeZero.pos q)
    (hd.eventually (eventually_gt_atTop 0)) (Eventually.of_forall hord) hreg ?_ ?_ ?_ ?_ hv
  · apply Eventually.of_forall
    intro n
    have hu : 2 ≤ 12*(1+(s:ℝ))^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (12*(1+(s:ℝ))^2) * d n := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
      _ ≤ (12*(1+(s:ℝ))^2) * (q*(d n:ℝ)) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hq) (by positivity)
      _ = _ := mul_comm _ _
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
  · simpa only [mul_zero] using hw.const_mul ((1+(s:ℝ))^80)
  · simpa only [mul_zero] using hv'.const_mul ((1+(s:ℝ))^80)

theorem fixed_window_strict (q s : ℕ) (hq : 0 < q) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], Fintype.card V = 2*q*d → G.IsRegularOfDegree d →
      ¬ IsBlockUnion G q d →
        matchingCount G (q*d-s) < matchingCount (blockGraph q d) (q*d-s) := by
  classical
  by_contra! h
  choose d hd W inst G dec hn hr hg hv using h
  let _ : ∀ n, Fintype (W n) := inst
  let _ : ∀ n, DecidableRel (G n).Adj := dec
  let _ : NeZero q := ⟨hq.ne'⟩
  have ht : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  have he := fixed_window_rigidity G ht (Eventually.of_forall hr) hn (Eventually.of_forall hv)
  obtain ⟨n,hg'⟩ := he.exists
  exact (hg n).false hg'.some

#print axioms fixed_window_strict
end KiwiLean.R552
