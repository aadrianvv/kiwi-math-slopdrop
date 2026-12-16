import KiwiLean.R552.InitialTest
import KiwiLean.R552.StrictOccupancy

/-!
# One initial-range step, including its exact nonnegative slack
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Initial

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {D t M q : ℕ} {h k : ℕ → ℝ}

def loss (t : ℕ) (h : ℕ → ℝ) : ℝ := ∑ J : SizedMatching G t, graphSlack G J.1 h

lemma loss_nonneg (t : ℕ) (hh : Antitone h) : 0 ≤ loss G t h :=
  sum_nonneg fun _ _ => graphSlack_nonneg G hh

lemma loss_block (q d t : ℕ) (h : ℕ → ℝ) : loss (blockGraph q d) t h = 0 := by
  unfold loss
  rw [← deletionStatistic_slack _ (blockGraph_regular q d),deletionStatistic_blockGraph,sub_self]

lemma start (hr : G.IsRegularOfDegree (D+1)) (h : ℕ → ℝ) :
    deletionStatistic G 0 (test D h) = Fintype.card V * test D h (D+1) := by
  have he : deletionStatistic G 0 (test D h) = deletionStatistic G 0 (fun _ => test D h (D+1)) := by
    unfold deletionStatistic
    refine sum_congr rfl fun J _ => sum_congr rfl fun u _ => ?_
    rw [card_eq_zero.mp J.2.2,freeDegree_empty,hr.degree_eq]
  rw [he,deletionStatistic_const]
  simp

def scale (D M t : ℕ) : ℝ := ((D:ℝ)+1) * (M-(t+1)) / (t+1)

lemma scale_large (ht : 12*(t+1) ≤ M) : 11*(D:ℝ) ≤ scale D M t := by
  have he : 12*((t:ℝ)+1) ≤ M := by exact_mod_cast ht
  rw [scale,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ D by positivity),he,
    Nat.cast_nonneg (α := ℝ) t]

private lemma portion (hn : Fintype.card V = 2*M) (ht : t+1 ≤ M) (h : ℕ → ℝ) :
    deletionStatistic G (t+1) (fun _ => ((D:ℝ)+1)*h 0) =
      scale D M t * h 0 * deletionStatistic G t (fun r => (r:ℝ)) := by
  rw [deletionStatistic_const,hn,deletionStatistic_degree,scale,
    Nat.cast_sub (Nat.mul_le_mul_left 2 ht)]
  push_cast
  field_simp

lemma step_identity (hr : G.IsRegularOfDegree (D+1)) (hn : Fintype.card V = 2*M)
    (ht : t+1 ≤ M) (hk : Step D h (scale D M t) k) :
    deletionStatistic G (t+1) (test D h) + loss G t h = deletionStatistic G t (test D k) := by
  have h₁ : deletionStatistic G (t+1) (test D h) =
      deletionStatistic G (t+1) (fun _ => ((D:ℝ)+1)*h 0) -
        deletionStatistic G (t+1) (fun r => ((D:ℝ)+1-r)*h r) := by
    simp only [deletionStatistic,test,sum_sub_distrib]
  have h₂ : deletionStatistic G t (test D k) =
      scale D M t * h 0 * deletionStatistic G t (fun r => (r:ℝ)) -
        deletionStatistic G t (fun r => (r:ℝ)*(↑(r-1):ℝ)*h (r-1)) := by
    simp only [deletionStatistic,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun J _ => sum_congr rfl fun u _ => ?_
    exact hk _ ((freeDegree_le G J.1 u).trans_eq (hr.degree_eq u))
  have hs := deletionStatistic_slack (t := t) G hr h
  push_cast at hs
  rw [h₁,h₂,portion G hn ht,loss,← hs]
  ring

#print axioms step_identity
end KiwiLean.R552.Initial
