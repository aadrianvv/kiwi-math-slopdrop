import KiwiLean.R552.Codegrees
import KiwiLean.R552.SwitchFlags

/-!
# Cost of reserving two endpoints

Only triples touching the reserve are dropped, apart from the zero
diagonal. Each position of an ordered triple costs at most 8 n².
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

def restricted (u v : V) : ℝ :=
  ∑ a, ∑ b, ∑ z, (delta G {u,v} (sigma G u v) a b z)^2

def cost (u v a : V) : ℝ := if a ∈ ({u,v} : Finset V) then 4 else 0

def raw (u v a b z : V) : ℝ :=
  if G.Adj a z ∧ G.Adj b z then (sigma G u v a - sigma G u v b)^2 else 0

omit [Fintype V] in
lemma raw_le (u v a b z : V) :
    raw G u v a b z ≤ (delta G {u,v} (sigma G u v) a b z)^2 +
      (cost u v a + cost u v b + cost u v z) := by
  have hn (w : V) : 0 ≤ cost u v w := by unfold cost; split <;> norm_num
  have hu : raw G u v a b z ≤ 4 := by
    unfold raw
    split
    · have h := (sigma_bound G u v a b).1
      rw [abs_le] at h
      nlinarith [h.1,h.2]
    · norm_num
  have hp := sq_nonneg (delta G {u,v} (sigma G u v) a b z)
  by_cases ha : a ∈ ({u,v} : Finset V)
  · have H : cost u v a = 4 := ite_eq_left ha
    linarith [hn b,hn z]
  by_cases hb : b ∈ ({u,v} : Finset V)
  · have H : cost u v b = 4 := ite_eq_left hb
    linarith [hn a,hn z]
  by_cases hz : z ∈ ({u,v} : Finset V)
  · have H : cost u v z = 4 := ite_eq_left hz
    linarith [hn a,hn b]
  by_cases hab : a = b
  · subst b
    simp [raw,delta,eligible,cost,ha,hz]
  · simp only [raw,delta,eligible,ha,hb,hz,ne_eq,hab,not_false_eq_true,true_and,cost,ite_false]
    split <;> simp

lemma discrepancy_raw (u v : V) : discrepancy G u v = ∑ a, ∑ b, ∑ z, raw G u v a b z := by
  simp only [discrepancy,common_ite,sum_mul,ite_mul,one_mul,zero_mul,raw]

omit [DecidableEq V] in
lemma sum_three (f : V → ℝ) :
    (∑ a, ∑ b, ∑ z, (f a + f b + f z)) = 3 * (Fintype.card V : ℝ)^2 * ∑ a, f a := by
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum]
  ring

lemma cost_sum (u v : V) : (∑ a, cost u v a) ≤ 8 := by
  have he : univ.filter (· ∈ ({u,v} : Finset V)) = ({u,v} : Finset V) := by ext; simp
  rw [show (∑ a, cost u v a) = ∑ a ∈ univ with a ∈ ({u,v} : Finset V), (4:ℝ) from
    (sum_filter _ _).symm, he, sum_const,nsmul_eq_mul]
  have hc : (({u,v} : Finset V).card : ℝ) ≤ 2 := by
    exact_mod_cast (card_insert_le u ({v} : Finset V)).trans (by simp)
  linarith

theorem discrepancy_le (u v : V) :
    discrepancy G u v ≤ restricted G u v + 24 * (Fintype.card V : ℝ)^2 := by
  rw [discrepancy_raw]
  refine le_trans (sum_le_sum fun a _ => sum_le_sum fun b _ =>
      sum_le_sum fun z _ => raw_le G u v a b z) ?_
  simp only [sum_add_distrib]
  unfold restricted
  refine add_le_add le_rfl ?_
  have h := sum_three (cost u v)
  simp only [sum_add_distrib] at h
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_left (cost_sum u v) (sq_nonneg (Fintype.card V : ℝ))]

#print axioms discrepancy_le
end KiwiLean.R552.Switch
