import KiwiLean.R199.DyadicRounding
import KiwiLean.R199.BoundedPhase

/-!
# An unconditional dyadic certificate on almost every original point

A dense subset with equal parity of subset-product lengths has,
up to any fixed positive fractional error, an exact dyadic target
cover. The reciprocal mass bound is independent of that error.
The integer N need not be restricted to a subsequence.
-/

namespace KiwiLean.R199

open Finset Filter Real
noncomputable section

theorem union_bound {A B D : Finset ℕ} (h : A ⊆ B ∪ D) :
    (A.card:ℝ) ≤ B.card + (D.card:ℝ) := by
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

theorem dyadic_certificate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ A ⊆ segment N, EqualParity A → 33/40*(N:ℝ) ≤ A.card →
        ∃ g : Phase, g.IsDyadic ∧ mass (g.support N) ≤ C ∧
          ((A \ g.target N).card : ℝ) ≤ ε*N := by
  obtain ⟨C, one, cert⟩ := bounded_phase
  have cp := zero_lt_one.trans_le one
  refine ⟨C, one, ?_⟩
  intro ε ep
  have third : 0 < ε/3 := by positivity
  obtain ⟨K, big⟩ := exists_nat_gt (2*C/(ε/3))
  have kp : 0 < K := by exact_mod_cast (show 0 < (K:ℝ) from lt_trans (by positivity) big)
  have size : 2*C ≤ ε/3*K := by linarith [(div_lt_iff₀ third).mp big]
  let η := ε/3/(1+C)^K
  have low : 0 < η := by unfold η; positivity
  obtain ⟨M, heavy⟩ := exists_nat_gt (C/η)
  have mp : 0 < M := by exact_mod_cast (show 0 < (M:ℝ) from lt_trans (by positivity) heavy)
  obtain ⟨t, tp, rounding⟩ := Dyadic.round M K mp
  filter_upwards [cert (ε/3) third, Phase.eventually_active tp] with N take shrink
  intro A sub par large
  obtain ⟨f, bound, misses_few⟩ := take A sub par large
  let P := activePrimes f N
  have prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  obtain ⟨U, _, light, g, dyad, supp, keeps⟩ :=
    rounding f P η low (bound.trans ((div_lt_iff₀ low).mp heavy).le)
  refine ⟨g, dyad, (mass_mono (supp N)).trans bound, ?_⟩
  have cut := longWords_bound prime bound N K kp size
  have sparse := Dyadic.loss_bound light low bound K N (u := 1) norm_one
  have cancel : (1+C)^K*η = ε/3 := mul_div_cancel₀ _ (by positivity)
  rw [cancel] at sparse
  have cover : A \ g.target N ⊆ misses A f (1/(log N)^6) ∪
      (longWords P N K ∪ Dyadic.loss f P U t K 1 N) := by
    intro n hn
    obtain ⟨ha, ng⟩ := mem_sdiff.mp hn
    have mem := sub ha
    by_cases off : 1/(log N)^6 < ‖1+f.value n‖
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, off⟩)
    apply mem_union_right
    by_cases len : K < (primeWord P n).length
    · exact mem_union_left _ (mem_filter.mpr ⟨mem, len⟩)
    apply mem_union_right
    have good := shrink f n mem (le_of_not_gt off)
    by_contra outside
    apply ng
    exact mem_filter.mpr ⟨mem, keeps n (le_of_not_gt len) good fun p hp hu =>
      outside (Dyadic.loss_covers prime mem (le_of_not_gt len) good hp hu)⟩
  refine (union_bound cover).trans ?_
  have split := union_bound (Subset.rfl :
    longWords P N K ∪ Dyadic.loss f P U t K 1 N ⊆ _)
  linarith

end
end KiwiLean.R199
