import KiwiLean.R552.PairFamilies

/-!
# An economical switch against selected edges with two bad ends

From an oriented bad--bad edge ab choose a matched neighbor x of a
whose free degree is small. Replace ab and xy by ax. In the output,
a determines x, the old partner b is a free bad vertex, and y is one
of only K+2 free neighbors of x. Charging the actual free bad count
avoids a second choice of neighbor or any independence assumption.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K x : ℝ} {M : State V} {d : ℕ}

def bothBad (B : Finset V) (M : State V) : Finset V :=
  B.filter fun a => a ∉ free M ∧ mate M a ∈ B

def usable (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) (M : State V) (a : V) :=
  (G.neighborFinset a).filter fun b =>
    b ∉ free M ∧ s(a,b) ∉ M ∧ (freeDegree G M b:ℝ) ≤ K

def forward (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (K : ℝ) (M : State V) :=
  pairs (bothBad B M) (usable G K M)

def partnerFlags (B : Finset V) (M : State V) : Finset (V × V) :=
  B.image fun a => (a,mate M a)

lemma partner_cost (B : Finset V) (hk : 0 ≤ K) (N : State V) :
    ((routes (partnerFlags B N) (fun _ => B ∩ free N) (capped G K N)).card:ℝ) ≤
      ((B.card:ℝ) * (K+2)) * vacancyCount B N := by
  rw [card_routes,Nat.cast_sum,vacancy_eq_card]
  refine (sum_le_size (L := (K+2) * ((B ∩ free N).card:ℝ)) ?_).trans ?_
  · intro p _
    rw [Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (capped_le hk _ _) (by positivity)
  · rw [← mul_assoc]
    have hb : ((partnerFlags B N).card : ℝ) ≤ B.card :=
      Nat.cast_le.mpr card_image_le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
      (by positivity)

theorem bad_exchange (B : Finset V) (hx : 0 ≤ x) (hk : 0 ≤ K) :
    gibbsMean G x (fun M => ((forward G B K M).card:ℝ)) ≤
      x * (((B.card:ℝ) * (K+2)) * vacancyMean G x B) := by
  refine (link_transport hx (forward G B K) (partnerFlags B)
    (fun N _ => B ∩ free N) (capped G K) ?_).trans ?_
  · intro M hM p hp
    obtain ⟨ha,hb⟩ := mem_pairs.mp hp
    obtain ⟨ha,ha',ha''⟩ := mem_filter.mp ha
    obtain ⟨hab,hb,hne,hb'⟩ := mem_filter.mp hb
    have h : CanLink G M p.1 p.2 := ⟨(G.mem_neighborFinset _ _).mp hab,ha',hb,hne⟩
    refine ⟨h,mem_image.mpr ⟨p.1,ha,?_⟩,mem_inter.mpr ⟨ha'',?_⟩,
      h.mate_capped hM _ (Or.inr rfl) hb'⟩
    · exact Prod.ext rfl (mate_of_edge (h.valid hM) link_mark)
    · rw [h.free_after hM]
      exact mem_insert_self _ _
  · refine mul_le_mul_of_nonneg_left ?_ hx
    rw [vacancyMean,← mean_mul]
    exact mean_le G hx (fun N _ => partner_cost B hk N)

#print axioms bad_exchange
end KiwiLean.R552.High
