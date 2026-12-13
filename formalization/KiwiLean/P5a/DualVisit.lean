import KiwiLean.P5a.DualSite

/-! No missing crossing: the skeleton index visits every integer and
each edge is paid at an actual event. Hence distinct words cannot
describe the same terminated trajectory. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

variable {R : ℝ} {N : ℕ} {ω : Tape}

def boundary (s : State) (k : ℕ) := ¬ live s.2.1 ∧ s.2.2 = k

theorem boundary_data {s : State} {k : ℕ} (h : boundary s k) :
    remain s = k ∧ offset R s = 0 := by
  simp [remain,offset,h.1,h.2]

theorem visits (i : ℕ) (hi : i ≤ time R N ω) (k : ℕ)
    (hk : remain (path R N i ω) ≤ k) (hN : k ≤ N) :
    ∃ j ≤ i, boundary (path R N j ω) k := by
  induction i with
  | zero =>
    have hh : N ≤ k := by simpa [path,initial,remain,live] using hk
    exact ⟨0,le_rfl,by simp [boundary,path,initial,live,le_antisymm hh hN]⟩
  | succ i ih =>
    have hs : active (path R N i ω) := by
      by_contra hn
      have hh := (stopping (R := R) (N := N) (ω := ω) ⟨i,hn⟩).2 i
      exact hn (hh.mpr hi)
    have he : remain (path R N i ω) = (path R N (i+1) ω).2.2 + 1 := by
      simp [left_remain hs,path,evolve,hs,after]
    by_cases h : remain (path R N i ω) ≤ k
    · obtain ⟨j,hj,hb⟩ := ih (Nat.le_of_succ_le hi) h
      exact ⟨j,hj.trans (Nat.le_succ _),hb⟩
    rw [remain] at hk
    split at hk
    · omega
    next hn => exact ⟨i+1,le_rfl,hn,by omega⟩

theorem visit_site {w : ℕ → Bool} (h : ω ∈ spells R N w)
    (ht : ¬ active (path R N (time R N ω) ω)) (k : ℕ) (hk : k ≤ N) :
    ∃ j ≤ time R N ω, boundary (path R N j ω) k ∧ pos R N j ω = site R N w k := by
  have he : remain (path R N (time R N ω) ω) = 0 := by
    have hh : ¬ live (path R N (time R N ω) ω).2.1 := fun hh ↦ ht (.inl hh)
    rw [remain,ite_eq_right hh]
    exact Nat.eq_zero_of_not_pos fun hn ↦ ht (.inr hn)
  obtain ⟨j,hj,hb⟩ := visits (time R N ω) le_rfl k (he.trans_le (Nat.zero_le _)) hk
  obtain ⟨hr,ho⟩ := boundary_data (R := R) hb
  exact ⟨j,hj,hb,by rw [(tracks h j hj).2.2,hr,ho,add_zero]⟩

theorem unique_word {u v : ℕ → Bool} (hr : 0 < R)
    (hu : ω ∈ spells R N u) (hv : ω ∈ spells R N v)
    (ht : ¬ active (path R N (time R N ω) ω)) (k : ℕ) (hk : k < N) : u k = v k := by
  have he (j : ℕ) (hj : j ≤ N) : site R N u j = site R N v j := by
    obtain ⟨i,hi,hb,hpos⟩ := visit_site hu ht j hj
    obtain ⟨h₁,h₂⟩ := boundary_data (R := R) hb
    rw [← hpos,(tracks hv i hi).2.2,h₁,h₂,add_zero]
  have hs (w : ℕ → Bool) : site R N w k =
      (if w k then R else -R) + site R N w (k+1) :=
    sum_eq_sum_Ico_succ_bot hk _
  have hh := he k hk.le
  rw [hs u,hs v,he (k+1) hk] at hh
  have hd := add_right_cancel hh
  cases hu' : u k <;> cases hv' : v k <;> simp [hu',hv'] at hd ⊢ <;> linarith

#print axioms visit_site
#print axioms unique_word
end
end KiwiLean.P5a.Crossing.Dual
