import KiwiLean.R552.UniformBad

/-!
# Exhaustion of the possibly unbounded parameters

With unbounded defect excluded by growing-defect transfer, a fixed
defect has bounded q by the real large-block limit. For each of the
remaining finitely many pairs (q,s), the fixed-block result bounds d.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace KiwiLean.R552.Threshold
namespace Exception

theorem no_vanishing (X : ℕ → Exception) {z : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, 1/(12*((X n).d:ℝ)) ≤ z n)
    (hz : ∀ᶠ n in atTop, ((X n).d:ℝ)/(12*(1+((X n).s:ℝ))^2) ≤ z n)
    (ht : Tendsto (fun n => (1+((X n).s:ℝ))^240 *
      logDiscrepancy (X n).G (X n).q (X n).d (z n)) atTop (𝓝 0)) : False := by
  obtain ⟨B,hB⟩ := floor
  have hh := ht.const_mul B
  rw [mul_zero] at hh
  obtain ⟨n,⟨hx',hz'⟩,hl⟩ := ((hx.and hz).and (hh.eventually (gt_mem_nhds zero_lt_one))).exists
  exact not_lt.mpr (hB (X n) (z n) hx' hz') hl

theorem bounded_s (ht : GrowingTransfer) :
    ∃ S : ℕ, ∀ b : Exception, b.s < S := by
  by_contra! h
  choose X hX using h
  have hs : Tendsto (fun n => (X n).s) atTop atTop := tendsto_atTop_mono hX tendsto_id
  obtain ⟨z,hx,hz,hl⟩ := ht (fun n => (X n).q) (fun n => (X n).d)
    (fun n => (X n).k) (fun n => (X n).s) (fun n => (X n).G)
    (fun n => (X n).hq) (fun n => (X n).hd) (fun n => (X n).late)
    (fun n => (X n).hk) (fun n => (X n).large) (fun n => (X n).regular)
    (fun n => (X n).violation) hs
  exact no_vanishing X hx hz hl

theorem bounded_q (s : ℕ) :
    ∃ Q : ℕ, ∀ b : Exception, b.s = s → b.q < Q := by
  by_contra! h
  choose X hs hX using h
  have hq : Tendsto (fun n => (X n).q) atTop atTop := tendsto_atTop_mono hX tendsto_id
  have ht := large_block_discrepancy (s := s) (d := fun n => (X n).d)
    (fun n => (X n).G) hq (Eventually.of_forall fun n => (X n).dpos)
    (Eventually.of_forall fun n => (X n).size_eq) (Eventually.of_forall fun n => (X n).regular)
    (Eventually.of_forall fun n => by rw [← hs n]; exact (X n).competition)
  refine no_vanishing X (z := fun n => ((X n).q:ℝ)*(X n).d) ?_ ?_ ?_
  · apply Eventually.of_forall
    intro n
    have hd : 1 ≤ ((X n).d:ℝ) := by exact_mod_cast (X n).dpos
    have hq' : 1 ≤ ((X n).q:ℝ) := by exact_mod_cast (X n).hq
    exact (div_le_self zero_le_one (by linarith only [hd] : 1 ≤ 12*((X n).d:ℝ))).trans
      (hd.trans (le_mul_of_one_le_left (by positivity) hq'))
  · apply Eventually.of_forall
    intro n
    have hq' : 1 ≤ ((X n).q:ℝ) := by exact_mod_cast (X n).hq
    have hU : 1 ≤ 12*(1+((X n).s:ℝ))^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (X n).s]
    exact (div_le_self (Nat.cast_nonneg _) hU).trans (le_mul_of_one_le_left (by positivity) hq')
  · have hh := ht.const_mul ((1+(s:ℝ))^240)
    rw [mul_zero] at hh
    exact hh.congr' (Eventually.of_forall fun n => by dsimp; rw [hs n])

def order (b : Exception) := 2*b.q*b.d

theorem bounded_pair (s q : ℕ) :
    ∃ N : ℕ, ∀ b : Exception, b.s = s → b.q = q → b.order < N := by
  by_cases hq : 0 < q
  · obtain ⟨d₀,hd⟩ := fixed_window_strict (q := q) s hq
    refine ⟨2*q*d₀, ?_⟩
    intro b hs hb
    subst q s
    have hdb : b.d < d₀ := by
      by_contra! hu
      exact not_lt.mpr b.competition (hd b.d hu b.G b.size_eq b.regular b.nonblock)
    exact Nat.mul_lt_mul_of_pos_left hdb (by positivity)
  · refine ⟨0, ?_⟩
    intro b _ hb
    exact (hq (hb ▸ b.hq)).elim

private theorem combine {ι : Type*} (a m : ι → ℕ)
    (ha : ∃ A : ℕ, ∀ i, a i < A)
    (hb : ∀ j, ∃ B : ℕ, ∀ i, a i = j → m i < B) :
    ∃ N : ℕ, ∀ i, m i < N := by
  obtain ⟨A,hA⟩ := ha
  choose B hB using hb
  refine ⟨∑ j ∈ range A, B j, fun i => ?_⟩
  exact (hB (a i) i rfl).trans_le (single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (hA i)))

theorem bounded_order (ht : GrowingTransfer) :
    ∃ N : ℕ, ∀ b : Exception, b.order < N := by
  refine combine Exception.s order (bounded_s ht) ?_
  intro s
  obtain ⟨Q,hQ⟩ := bounded_q s
  let I := {b : Exception // b.s = s}
  have hh : ∃ N : ℕ, ∀ i : I, i.val.order < N := by
    refine combine (fun i : I => i.val.q) (fun i => i.val.order)
      ⟨Q,fun i => hQ i.val i.property⟩ ?_
    intro q
    obtain ⟨N,hN⟩ := bounded_pair s q
    exact ⟨N,fun i => hN i.val i.property⟩
  obtain ⟨N,hN⟩ := hh
  exact ⟨N,fun b hb => hN ⟨b,hb⟩⟩

#print axioms bounded_q
#print axioms bounded_order
end Exception
end KiwiLean.R552.Threshold
