import KiwiLean.R199.SignGain

/-!
# Uniform descent to a real sign

Only the large-positive-fibre implication is needed here, supplied
as a finite hypothesis at N and threshold T. The margin can come
either from an excess of targets or from the neutral points of the
unchanged phase. No error is summed over the dyadic exponent.
-/

namespace KiwiLean.R199.Phase

open Finset
noncomputable section

def neutral (g : Phase) (N : ℕ) := segment N \ hit (g.support N) N

theorem neutral_one {g : Phase} {N n : ℕ} (h : n ∈ g.neutral N) : g.value n = 1 :=
  g.one_of_avoids (mem_sdiff.mp h).1 (mem_sdiff.mp h).2

theorem target_disjoint_neutral (g : Phase) (N : ℕ) :
    Disjoint (g.target N) (g.neutral N) := by
  apply disjoint_left.mpr
  intro n hn neutral
  have he := (mem_filter.mp hn).2.symm.trans (neutral_one neutral)
  norm_num at he

theorem Represents.load_le {g : Phase} {N j : ℕ} {h : Sign} (rep : g.Represents N j h) :
    g.load N j ≤ mass (h.negPrimes N) + g.load N (j+1) := by
  have sub : g.level N j ⊆ h.negPrimes N ∪ g.level N (j+1) := by
    intro p hp
    by_cases mem : p ∈ g.level N (j+1)
    · exact mem_union_right _ mem
    · exact mem_union_left _ (rep.1 (mem_sdiff.mpr ⟨hp, mem⟩))
  exact (mass_mono sub).trans (PhaseRatios.mass_union_le _ _)

private theorem next {g : Phase} {N j : ℕ} {T : ℝ} (pos : 0 < N)
    (few : ((Nat.primesLE N).card : ℝ) ≤ (1/200)*N)
    (large : 82/100*(N:ℝ) ≤ (g.target N).card)
    (threshold : T ≤ (g.target N).card + ((g.neutral N).card:ℝ) -
      3*((Nat.primesLE N).card:ℝ)/2)
    (real : ∀ h : Sign, T ≤ (h.positive N).card → mass (h.negPrimes N) < 1/3)
    (small : g.load N (j+2) < 1/4) : g.load N (j+1) < 1/4 := by
  let F := g.target N ∪ g.neutral N
  have sub : F ⊆ segment N := union_subset (filter_subset _ _) sdiff_subset
  have same (n : ℕ) (hn : n ∈ F) : g.value n ^ (2^(j+1) : ℕ) = ((1:ℝ):ℂ) := by
    rcases mem_union.mp hn with target|neutral
    · rw [(mem_filter.mp target).2, pow_succ', pow_mul]
      norm_num
    · rw [neutral_one neutral, one_pow, Complex.ofReal_one]
  obtain ⟨h, rep, bound⟩ := gain (Or.inl rfl) sub same
  have keep : T ≤ (h.positive N).card := by
    have nonneg : 0 ≤ g.load N (j+2) := mass_nonneg _
    have gain_nonneg : 0 ≤ (N:ℝ) * g.load N (j+2) * (1 - 3*g.load N (j+2)) :=
      mul_nonneg (by positivity) (by linarith)
    change T ≤ ((h.fibre N 1).card:ℝ)
    have size : (F.card : ℝ) = (g.target N).card + ((g.neutral N).card:ℝ) := by
      exact_mod_cast card_union_of_disjoint (g.target_disjoint_neutral N)
    linarith
  apply quarter pos few large
  linarith [rep.load_le, real h keep]

theorem descend {g : Phase} {N : ℕ} {T : ℝ} (dyad : g.IsDyadic) (pos : 0 < N)
    (few : ((Nat.primesLE N).card : ℝ) ≤ (1/200)*N)
    (large : 82/100*(N:ℝ) ≤ (g.target N).card)
    (threshold : T ≤ (g.target N).card + ((g.neutral N).card:ℝ) -
      3*((Nat.primesLE N).card:ℝ)/2)
    (real : ∀ h : Sign, T ≤ (h.positive N).card → mass (h.negPrimes N) < 1/3) :
    g.load N 1 < 1/4 := by
  obtain ⟨r, rp, roots⟩ := dyad
  have empty : g.level N r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    exact (mem_level.mp hp).2 (roots p)
  have init : g.load N r < 1/4 := by rw [load, empty, mass, sum_empty]; norm_num
  have all (j d : ℕ) (eq : j+1+d = r) : g.load N (j+1) < 1/4 := by
    induction d generalizing j with
    | zero => rw [Nat.add_zero] at eq; rw [eq]; exact init
    | succ d ih =>
      apply next pos few large threshold real
      exact ih (j+1) (by omega)
  exact all 0 (r-1) (by omega)

/-- The last projection nearly agrees on the original points,
with the error controlled by the same mass giving the gain. -/
theorem finish {g : Phase} {N : ℕ} (small : g.load N 1 < 1/4) :
    ∃ h : Sign, (g.target N).card + N*g.load N 1/8 -
        3*((Nat.primesLE N).card:ℝ)/2 ≤ (h.negative N).card ∧
      (((g.target N) \ h.negative N).card:ℝ) ≤ N*g.load N 1 := by
  have seg : g.target N ⊆ segment N := filter_subset _ _
  have minus (n : ℕ) (hn : n ∈ g.target N) : g.value n ^ (2^0 : ℕ) = ((-1:ℝ):ℂ) := by
    rw [pow_zero, pow_one, (mem_filter.mp hn).2, Complex.ofReal_neg, Complex.ofReal_one]
  obtain ⟨h, rep, bound⟩ := gain (Or.inr rfl) seg minus
  refine ⟨h, ?_, ?_⟩
  · have nn : 0 ≤ g.load N 1 := mass_nonneg _
    have extra : 0 ≤ (N:ℝ)*g.load N 1*(1/4-g.load N 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr small.le)
    change _ ≤ ((h.fibre N (-1)).card:ℝ)
    linarith
  have sub : g.target N \ h.negative N ⊆ hit (g.level N 1) N := by
    intro n hn
    obtain ⟨mem, no⟩ := mem_sdiff.mp hn
    by_contra avoid
    apply no
    exact mem_filter.mpr ⟨seg mem, Complex.ofReal_injective
      ((rep.2 n (seg mem) avoid).trans (minus _ mem))⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (hit_bound _ _)

end
end KiwiLean.R199.Phase
