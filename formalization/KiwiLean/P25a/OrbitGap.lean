import KiwiLean.P25a.AllModels
import KiwiLean.P25a.PairGap

/-! R407. Monadic NIP and the exponential-to-factorial gap for
unordered finite-set orbits. The sole categoricity input is the
Ryll–Nardzewski condition of finitely many automorphism orbits at
each finite tuple length. There is no arity bound. -/

namespace KiwiLean.P25a
open Finset Filter Real KiwiLean.R418 FirstOrder FirstOrder.Language
set_option autoImplicit false

variable {α : Type*} [Infinite α] [Countable α] [DecidableEq α]

theorem NoPairCoding.splits {G : GroupOn α} (h : NoPairCoding G Set.univ) (cl : Closed G)
    (o : ∀ n, Finite (TupleOrbits G α n)) : ∃ k, Splits G k := by
  have laws := h.tuple_laws o
  have rows := laws.rows
  have seq := laws.sequences
  have bound := uniform_palette rows seq laws o
  obtain ⟨n,test⟩ := rows.uniform_order o
  let m := (n+4)+(n+4)+5
  obtain ⟨b,hb⟩ := retained o ((m+1)+(m+1))
  refine ⟨b+m,splits_of_cuts ?_⟩
  intro W hw
  obtain ⟨I,ind,e,hit⟩ := hb W hw
  by_cases c : Carrier G I
  · exact c.cut cl (oligo_univ o) seq bound (seq.frame test) (by unfold m; omega) e hit
  apply rows.cut laws.tail cl o (row_of_not_carrier ind c) (by unfold m; omega)
  let d := (Fin.castAddOrderEmb (m+1) (n := m+1)).trans e
  have large := many_side (I := I) (W := W) (X := Set.range I) d (fun _ => hit _)
    (fun i => Set.mem_range_self (d i))
  unfold m at large
  omega

private theorem beats_exponential {c : ℝ} (hc : 0 < c) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, (C : ℝ)^n < (c*n/(log n)^2)^n := by
  have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (C : ℝ)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds hc),eventually_gt_atTop 1] with n small pos
  have big : (1 : ℝ) < n := by exact_mod_cast pos
  have hn : (0 : ℝ) < n := zero_lt_one.trans big
  have hl := log_pos big
  change (C : ℝ)*((log n)^2 * exp (-log n)) < c at small
  rw [exp_neg,exp_log hn,← div_eq_mul_inv,← mul_div_assoc,div_lt_iff₀ hn] at small
  exact pow_lt_pow_left₀ ((lt_div_iff₀ (by positivity)).mpr small) (by positivity) (by omega)

variable {L : Language} [L.Structure α] [Countable L.Symbols]
    (o : ∀ n, Finite (TupleOrbits (automorphisms L α) α n))
include o

theorem factorial_gap (h : ¬MonadicallyNIP L α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (c*n/(Real.log n)^2)^n ≤ (Nat.card (SetOrbits (automorphisms L α) α n) : ℝ) := by
  apply gap_of_pair_coding o
  intro no
  obtain ⟨k,split⟩ := no.splits (automorphisms_closed L α) o
  exact h (Splits.monadic o split)

theorem monadicallyNIP_iff_exponential :
    MonadicallyNIP L α ↔
      ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card (SetOrbits (automorphisms L α) α n) ≤ C^n := by
  refine ⟨exponential_orbit_growth o,?_⟩
  rintro ⟨C,h⟩
  by_contra no
  obtain ⟨c,hc,gap⟩ := factorial_gap o no
  obtain ⟨n,hn,above,below⟩ := ((eventually_ge_atTop 1).and
    ((beats_exponential hc C).and gap)).exists
  exact (above.trans_le below).not_ge (by exact_mod_cast h n hn)

/-- The equivalence together with the lower growth rate when it fails. -/
theorem orbit_gap :
    (MonadicallyNIP L α ↔ AtMostExponential (automorphisms L α)) ∧
    (¬MonadicallyNIP L α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (c*n/(Real.log n)^2)^n ≤ (Nat.card (SetOrbits (automorphisms L α) α n) : ℝ)) :=
  ⟨monadicallyNIP_iff_exponential o,factorial_gap o⟩

#print axioms factorial_gap
#print axioms monadicallyNIP_iff_exponential
#print axioms orbit_gap
end KiwiLean.P25a
