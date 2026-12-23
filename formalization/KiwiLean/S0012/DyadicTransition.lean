import KiwiLean.S0012.RoutePolicy
import Mathlib.Data.Rat.Cast.Order

/-! A purely arithmetic witness distinguishing the noisy local law from the
atomless UNIF split. Candidate sets are finite, and the noise is dyadic;
thus every true transition belongs to the countable embedded rationals. -/
namespace KiwiLean.S0012
open Set
open scoped Classical
noncomputable section

theorem unifSplit_rat (A : Finset ℕ) (i : ℕ) : ∃ q : ℚ,(q:ℝ)=unifSplit A i := by
  by_cases h : i∈A
  · exact ⟨(A.card:ℚ)⁻¹,by simp [unifSplit,h]⟩
  · exact ⟨0,by simp [unifSplit,h]⟩

theorem noise_rat (n : ℕ) : ∃ q : ℚ,(q:ℝ)=noise n := ⟨(1/2:ℚ)^(n+1),by norm_num [noise]⟩

theorem positiveSplit_rat (n : ℕ) (C A : Finset ℕ) (i : ℕ) : ∃ q : ℚ,(q:ℝ)=positiveSplit n C A i := by
  obtain ⟨q,hq⟩ := unifSplit_rat C i
  by_cases h : A.Nonempty
  · obtain ⟨r,hr⟩ := unifSplit_rat A i; obtain ⟨u,hu⟩:=noise_rat n
    exact ⟨(1-u)*r+u*q,by push_cast; simp only [hq,hr,hu,positiveSplit,h,ite_true]⟩
  · exact ⟨q,by simp only [positiveSplit,h,ite_false,hq]⟩

theorem Schedule.transition_rat (s : Schedule) (T : Tree) (i : ℕ) : ∃ q : ℚ,(q:ℝ)=s.transition T i := by
  unfold Schedule.transition
  cases s.rankCode T with
  | zero => exact unifSplit_rat _ _
  | succ k => exact positiveSplit_rat _ _ _ _

#print axioms Schedule.transition_rat
end
end KiwiLean.S0012
