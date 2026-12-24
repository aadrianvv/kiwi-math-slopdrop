module

public import KiwiLean.R192.MixedDiscriminantNormalized
public import KiwiLean.R192.BernoulliReplacement

@[expose] public section

/-! # One conditional Bernoulli step on actual matrix mixed discriminants -/

namespace KiwiLean.R192.MixedBernoulliStep

open Matrix MixedDiscriminantPositivity MixedDiscriminantNormalized BernoulliReplacement
open scoped BigOperators
noncomputable section
variable {n : ℕ}

theorem mixed_monotone_slots (A B : Fin n → Slot n)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hAB : ∀ i, (B i - A i).PosSemidef) : mixed A ≤ mixed B := by
  classical
  let F (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then B i else A i
  have h : ∀ s, mixed A ≤ mixed (F s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have he : F ∅ = A := by funext i; simp [F]
      simp [he]
    | insert k s hk ih =>
      apply ih.trans
      have he : F (insert k s) = Function.update (F s) k (B k) := by
        funext i
        by_cases hi : i = k
        · subst i
          simp [F]
        · simp [F, hi]
      have hs : Function.update (F s) k (A k) = F s := by
        rw [show A k = F s k by simp [F, hk], Function.update_eq_self]
      rw [he]
      conv_lhs => rw [← hs]
      exact mixed_update_mono (F s) k (A k) (B k)
        (fun i _ => by by_cases hi : i ∈ s <;> simp [F, hi, hA, hB]) (hAB k)
  have huniv : F Finset.univ = B := by funext i; simp [F]
  simpa [huniv] using h Finset.univ

theorem mixed_mean_replacement_le {p : ℝ} (pLo : 0 ≤ p) (pHi : p ≤ 1)
    (A B : Fin n → Slot n)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hAB : ∀ i, (B i - A i).PosSemidef) :
    p * mean p (fun b => if b then mixed B else mixed A) ≤
      mean p (fun b => indicator b * (if b then mixed B else mixed A)) := by
  apply mean_replacement_le pLo pHi
  simpa using mixed_monotone_slots A B hA hB hAB

end
end KiwiLean.R192.MixedBernoulliStep
