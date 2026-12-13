module

public import KiwiLean.P16a.CriticalPrimes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Order statistics of ω. Counting the upper level sets keeps repetitions,
including when the specified rank is in the middle of a tied layer. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real
noncomputable section

def omegaTail (n r : ℕ) := {x ∈ Icc 1 n | r ≤ x.primeFactors.card}

def omegaQuantile (n t : ℕ) : ℕ :=
  (Icc 1 n).sup fun x =>
    if t ≤ (omegaTail n x.primeFactors.card).card then x.primeFactors.card else 0

lemma omegaTail_anti {n r s : ℕ} (hrs : r ≤ s) : omegaTail n s ⊆ omegaTail n r :=
  fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hrs.trans (mem_filter.mp hx).2⟩

lemma le_omegaQuantile {n t r : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    r ≤ omegaQuantile n t ↔ t ≤ (omegaTail n r).card := by
  constructor
  · intro h
    by_cases hr : r = 0
    · simpa [omegaTail,hr] using htn
    have hex : ∃ x ∈ Icc 1 n, r ≤
        (if t ≤ (omegaTail n x.primeFactors.card).card then x.primeFactors.card else 0) := by
      by_contra! h'
      have hle : omegaQuantile n t ≤ r-1 :=
        Finset.sup_le fun x hx => Nat.le_sub_one_of_lt (h' x hx)
      omega
    obtain ⟨x,_,hx⟩ := hex
    split at hx
    · exact le_trans ‹t ≤ _› (card_le_card (omegaTail_anti hx))
    · omega
  · intro h
    obtain ⟨x,hx,hmin⟩ := exists_min_image (omegaTail n r) (fun x => x.primeFactors.card)
      (card_pos.mp (ht.trans h))
    have hx' : t ≤ (omegaTail n x.primeFactors.card).card :=
      h.trans (card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,hmin y hy⟩)
    unfold omegaQuantile
    refine le_trans ?_ (le_sup (f := fun z : ℕ =>
      if t ≤ (omegaTail n z.primeFactors.card).card then z.primeFactors.card else 0)
      (mem_filter.mp hx).1)
    rw [ite_eq_left hx']
    exact (mem_filter.mp hx).2

lemma quantile_high {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (omegaTail n (omegaQuantile n t + 1)).card < t :=
  lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((le_omegaQuantile ht htn).mpr h)

theorem quantile_bound {C : ℝ} :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n → (n:ℝ)/(log n)^C ≤ t →
      (omegaQuantile n t : ℝ) ≤ 4*(C+1)*log (log n) := by
  filter_upwards [eventually_large_support,eventually_gt_atTop 1] with n hl hn t ht htn hC
  have hp := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have ht' : 0 < (t:ℝ) := by positivity
  have hu := log_le_log (by positivity : 0 < (n:ℝ) / t)
    ((div_le_iff₀ ht').mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ (rpow_pos_of_pos hp C)).mp hC))
  rw [log_rpow hp] at hu
  by_contra! h
  have hcard : (t:ℝ) ≤
      (#{x ∈ Icc 1 n | 4 * (log ((n:ℝ)/t) + log (log n)) < (x.primeFactors.card:ℝ)} : ℝ) := by
    refine Nat.cast_le.mpr (((le_omegaQuantile ht htn).mp le_rfl).trans (card_le_card ?_))
    intro x hx
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩
    have hx' : (omegaQuantile n t:ℝ) ≤ x.primeFactors.card := Nat.cast_le.mpr (mem_filter.mp hx).2
    linarith
  linarith [hl t ht htn]

lemma quantile_typical_bound {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (h : t ≤ #{x ∈ Icc 1 n | log (log n)/2 ≤ (x.primeFactors.card : ℝ)}) :
    log (log n)/2 ≤ (omegaQuantile n t:ℝ) := by
  apply Nat.ceil_le.mp
  apply (le_omegaQuantile ht htn).mpr
  exact h.trans (card_le_card fun _ hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,Nat.ceil_le.mpr (mem_filter.mp hx).2⟩)

end
end KiwiLean.P16a
