import KiwiLean.R552.InitialComparison

/-!
# Exact qualifications at sizes zero through three

Sizes zero, one and two are insensitive to the regular graph.
At size three the first correction is exactly the triangle obstruction.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552
namespace Initial

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {q d D : ℕ}

lemma loss_const (t : ℕ) : loss G t (fun _ => 1) = 0 := by
  simp [loss,graphSlack,wedgeCorrection,degreeCorrection,freeEdgeSum]

lemma loss_zero_iff (hr : G.IsRegularOfDegree d)
    {h : ℕ → ℝ} (hh : Antitone h) (hs : ∀ i < d-1, h (i+1) < h i) :
    loss G 0 h = 0 ↔ ¬ KiwiLean.R549.TriangleWitness G := by
  constructor
  · intro h0 ht
    obtain ⟨u,v,w,huv,huw,hvw⟩ := ht
    let M : SizedMatching G 0 := ⟨∅,isMatching_empty,Finset.card_empty⟩
    have hu : u ∈ free M.1 := by simp [M,free]
    have hv : v ∈ freeNeighbors G M.1 u := (mem_freeNeighbors G).mpr ⟨by simp [M,free],huv⟩
    have hw : w ∈ (freeNeighbors G M.1 v).erase u := Finset.mem_erase.mpr
      ⟨huw.ne.symm,(mem_freeNeighbors G).mpr ⟨by simp [M,free],hvw⟩⟩
    exact (loss_pos G M hh (graphSlack_pos_of_triangle G hr hh hs hu hv hw huw)).ne' h0
  · intro ht
    have he := deletionStatistic_of_uniformFree (t := 0) G hr ht (fun M u v _ _ => by
      rw [card_eq_zero.mp M.2.2,freeDegree_empty,freeDegree_empty,hr.degree_eq,hr.degree_eq]) h
    rw [loss,← deletionStatistic_slack _ hr,he,sub_self]

lemma start_any (hr : G.IsRegularOfDegree d) (F : ℕ → ℝ) :
    deletionStatistic G 0 F = Fintype.card V * F d := by
  have he : deletionStatistic G 0 F = deletionStatistic G 0 (fun _ => F d) := by
    unfold deletionStatistic
    refine sum_congr rfl fun J _ => sum_congr rfl fun u _ => ?_
    rw [card_eq_zero.mp J.2.2,freeDegree_empty,hr.degree_eq]
  rw [he,deletionStatistic_const]
  simp

lemma count_one (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d) :
    matchingCount G 1 = matchingCount (blockGraph q d) 1 := by
  have he : deletionStatistic G 0 (fun r => (r:ℝ)) =
      deletionStatistic (blockGraph q d) 0 (fun r => (r:ℝ)) := by
    rw [start_any G hr,start_any _ (blockGraph_regular _ _),hn,block_size]
  rw [deletionStatistic_degree,deletionStatistic_degree] at he
  exact_mod_cast mul_left_cancel₀ (by positivity) he

private lemma first_step (h : ℕ → ℝ) (hr' : G.IsRegularOfDegree (D+1)) :
    deletionStatistic G 1 (test D h) + loss G 0 h =
    (matchingCount G 1:ℝ) * (Fintype.card V - 2*1 : ℕ) * (((D:ℝ)+1)*h 0) -
      Fintype.card V * ((D+1:ℝ)*D*h D) := by
  have h₁ : deletionStatistic G 1 (test D h) =
      deletionStatistic G 1 (fun _ => ((D:ℝ)+1)*h 0) -
        deletionStatistic G 1 (fun r => ((D:ℝ)+1-r)*h r) := by
    simp only [deletionStatistic,test,sum_sub_distrib]
  have hs := deletionStatistic_slack (t := 0) G hr' h
  rw [start_any G hr'] at hs
  simp only [Nat.add_sub_cancel,Nat.cast_succ,zero_add] at hs
  rw [h₁,deletionStatistic_const,loss,← hs]
  ring

lemma at_one (hn : Fintype.card V = 2*q*(D+1)) (hr : G.IsRegularOfDegree (D+1))
    (h : ℕ → ℝ) :
    deletionStatistic G 1 (test D h) + loss G 0 h =
      deletionStatistic (blockGraph q (D+1)) 1 (test D h) := by
  have hb := first_step _ h (blockGraph_regular q (D+1))
  rw [loss_block,add_zero] at hb
  rw [first_step G h hr,hb,hn,block_size,count_one G hn hr]

lemma count_two (hn : Fintype.card V = 2*q*(D+1)) (hr : G.IsRegularOfDegree (D+1)) :
    matchingCount G 2 = matchingCount (blockGraph q (D+1)) 2 := by
  have he := at_one G hn hr (fun _ => 1)
  rw [test_one,loss_const,add_zero,deletionStatistic_degree,deletionStatistic_degree] at he
  exact_mod_cast mul_left_cancel₀ (by positivity) he

lemma count_three (hn : Fintype.card V = 2*q*(D+1)) (hr : G.IsRegularOfDegree (D+1))
    (hm : 2 ≤ q*(D+1)) :
    matchingCount G 3 = matchingCount (blockGraph q (D+1)) 3 ↔ ¬ KiwiLean.R549.TriangleWitness G := by
  let c := scale D (q*(D+1)) 1
  let k := fun r : ℕ => c - D - r
  have hk : Step D (fun _ => 1) c k := by
    intro r _
    cases r <;> simp [test,k]
    ring
  have ha := step_identity (t := 1) G hr (hn.trans (Nat.mul_assoc _ _ _)) hm hk
  have hb := step_identity (t := 1) _ (blockGraph_regular q (D+1))
    ((block_size _ _).trans (Nat.mul_assoc _ _ _)) hm hk
  have hc := at_one G hn hr k
  rw [test_one,loss_const,add_zero,deletionStatistic_degree] at ha hb
  rw [← ha,← hb] at hc
  have hu : Antitone k := fun i j h => sub_le_sub_left (by exact_mod_cast h) _
  have hs : ∀ i < D+1-1, k (i+1) < k i := fun i _ => by simp [k]
  rw [← loss_zero_iff G hr hu hs]
  constructor
  · intro he
    rw [he] at hc
    exact add_left_cancel (hc.trans (add_zero _).symm)
  · intro he
    rw [he,add_zero] at hc
    exact_mod_cast mul_left_cancel₀ (by positivity) hc

end Initial

theorem upper_matching_small {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q d : ℕ} (hd : 0 < d) (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d) :
    (∀ k ≤ 2, matchingCount G k = matchingCount (blockGraph q d) k) ∧
    (3 ≤ q*d → (matchingCount G 3 = matchingCount (blockGraph q d) 3 ↔
      ¬ KiwiLean.R549.TriangleWitness G)) := by
  classical
  obtain ⟨D,rfl⟩ : ∃ D : ℕ, d = D+1 := ⟨d-1,by omega⟩
  refine ⟨?_,fun h => Initial.count_three G hn hr (by omega)⟩
  intro k hk
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · simp
  · exact Initial.count_one G hn hr
  · exact Initial.count_two G hn hr

#print axioms upper_matching_small
end KiwiLean.R552
