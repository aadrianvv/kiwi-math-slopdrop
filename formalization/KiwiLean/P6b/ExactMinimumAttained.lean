import KiwiLean.P6b.ExactParallelMinimum
import KiwiLean.P6b.ExactInternalWitness

/-! No numerical entry is a relaxation: every one occurs as an actual
extension count at the prescribed comparison count. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset

theorem minimum_score_attained {k n : ℕ} {p x : ℝ} (hk : 1 ≤ k)
    (h : x ∈ minimumScores k p n) :
    ∃ l, Realizes n (n.choose 2 - targetEdges p n) l ∧ (l:ℝ) = x := by
  rcases h with ⟨m,hm,hn,h⟩|⟨m,i,r,hm,hn,_,hi,he,rfl⟩
  · rcases h with ⟨he,rfl⟩|⟨a,b,d,hab,hs,hl,hd,ht,he,rfl⟩
    · let i : Fin k := ⟨0,hk⟩
      simpa only [Nat.cast_zero,zero_add,one_mul] using
        internal_minimum_attained (h := 0) hm hn he (hm i)
    · obtain ⟨c,l,hr,hc,hl'⟩ := feasible_rectangle m hab hd ht hs hl
      rw [hn] at hr hc hl'
      rw [count_of_sizes hn he hc] at hr
      exact ⟨l,hr,hl'⟩
  · exact internal_minimum_attained hm hn he hi

#print axioms minimum_score_attained
end KiwiLean.P6b.Exact
