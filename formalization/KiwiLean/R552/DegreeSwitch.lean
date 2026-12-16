import KiwiLean.R552.ReserveCost
import KiwiLean.R552.SwitchCovariance
import KiwiLean.R552.FreeProbability

/-!
# Detecting neighbor disagreement in the actual tilted matching law

The reserve consists of the endpoints u,v of the free edge. A lower
bound on probabilities of sets of at most five free vertices controls
the corresponding restricted sum. Summation over ordered edges matches
the half-normalized freeDegreeSquare used in the deletion slack.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

def edgeTest (u v : V) : Test V := onFree {u,v}
    (fun M => ((freeDegree G M v : ℝ) - (freeDegree G M u : ℝ))^2)

lemma vacant_sigma (u v : V) (M : Finset (Sym2 V)) :
    vacantSum (sigma G u v) M = (freeDegree G M u : ℝ) - freeDegree G M v := by
  simp only [vacantSum,sigma,sum_sub_distrib,sum_boole,freeDegree,freeNeighbors]

lemma energy_footprint (x : ℝ) (u v a b z : V) :
    gibbsMean G x (energy G {u,v} (sigma G u v) a b z) =
      (delta G {u,v} (sigma G u v) a b z)^2 * freeProbability G x {a,b,z,u,v} := by
  rw [freeProbability,← mean_mul]
  apply congrArg (gibbsMean G x)
  funext M
  have he : base {u,v} a b z M ↔ ({a,b,z,u,v} : Finset V) ⊆ free M := by
    simp only [base,insert_subset_iff]
    tauto
  simp only [energy,he,freeTest,mul_ite,mul_one,mul_zero]

omit [Fintype V] in
lemma card_five_le (a b z u v : V) : ({a,b,z,u,v} : Finset V).card ≤ 5 := by
  have ha := card_insert_le a ({b,z,u,v} : Finset V)
  have hb := card_insert_le b ({z,u,v} : Finset V)
  have hz := card_insert_le z ({u,v} : Finset V)
  have hu := card_insert_le u ({v} : Finset V)
  rw [card_singleton] at hu
  omega

theorem single_edge {x p : ℝ} (hx : 0 ≤ x)
    (hp : ∀ A : Finset V, A.card ≤ 5 → p ≤ freeProbability G x A) (u v : V) :
    (x*p) * restricted G u v ≤
      (48 * Fintype.card V) * gibbsMean G x (edgeTest G u v) := by
  let : Nonempty V := ⟨u⟩
  have h := switch_inequality G {u,v} (sigma G u v) hx
    (fun a b => (sigma_bound G u v a b).1) (fun a b => (sigma_bound G u v a b).2)
  have e : onFree {u,v} (fun M => (vacantSum (sigma G u v) M)^2) = edgeTest G u v := by
    simp only [edgeTest,vacant_sigma,sub_sq_comm (freeDegree G _ u : ℝ) (freeDegree G _ v : ℝ)]
  rw [e,triple_mean] at h
  refine le_trans ?_ h
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hx
  simp only [restricted,mul_sum,energy_footprint]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun z _ => ?_
  rw [mul_comm p]
  exact mul_le_mul_of_nonneg_left (hp _ (card_five_le a b z u v)) (sq_nonneg _)

lemma edge_sum (M : Finset (Sym2 V)) :
    ∑ u, ∑ v ∈ G.neighborFinset u, edgeTest G u v M = 2 * freeDegreeSquare G M := by
  rw [freeDegreeSquare,← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul,freeEdgeSum]
  rw [← sum_subset (subset_univ (free M))]
  · refine sum_congr rfl fun u hu => ?_
    have he : (G.neighborFinset u).filter (· ∈ free M) = freeNeighbors G M u := by
      ext v
      simp [and_comm]
    simp only [edgeTest,onFree,insert_subset_iff,singleton_subset_iff,hu,true_and]
    rw [← sum_filter,he]
  · intro u _ hu
    simp [edgeTest,onFree,insert_subset_iff,hu]

def totalRestricted : ℝ := ∑ u, ∑ v ∈ G.neighborFinset u, restricted G u v

theorem total_switch {x p : ℝ} (hx : 0 ≤ x)
    (hp : ∀ A : Finset V, A.card ≤ 5 → p ≤ freeProbability G x A) :
    (x*p) * totalRestricted G ≤ (96 * Fintype.card V) * gibbsMean G x (freeDegreeSquare G) := by
  have he : (∑ u, ∑ v ∈ G.neighborFinset u, gibbsMean G x (edgeTest G u v)) =
      2 * gibbsMean G x (freeDegreeSquare G) := by
    rw [← mean_mul]
    have h := funext (edge_sum G)
    rw [← h]
    simp_rw [mean_sum]
  rw [show (96:ℝ) * Fintype.card V = (48 * Fintype.card V) * 2 by ring,mul_assoc _ 2,← he]
  simp only [totalRestricted,mul_sum]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => single_edge G hx hp u v

#print axioms single_edge
#print axioms total_switch
end KiwiLean.R552.Switch
