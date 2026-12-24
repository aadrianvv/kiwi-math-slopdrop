import KiwiLean.R552.ImbalanceSwitch

/-!
# Weighted transport to an imbalanced block

Restrict the source of each switch only by a cap on selected wrong
edges and the absence of an imbalance. Output inverse counts are
bounded by selected candidate incidences and two free-neighbor caps.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Switch

variable {q d : ℕ} {M : State (Vert q d)}
    {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {B : Finset (Vert q d)} {K : ℕ} {x T : ℝ}

def starts (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (B : Finset (Vert q d)) (K : ℕ) (T : ℝ) (M : State (Vert q d)) :=
  if ¬ Skew K M ∧ selectedCount G M ≤ T then survivors G B K M else ∅

def ends (G : SimpleGraph (Vert q d)) (B : Finset (Vert q d))
    (K : ℕ) (T : ℝ) (M : State (Vert q d)) :=
  if Skew K M ∧ selectedCount G M ≤ T+1 then partnerFlags (B ∪ affected G B M) M else ∅

def multiplicity (B : Finset (Vert q d)) (K : ℕ) (T : ℝ) : ℝ :=
  (2 * B.card + 2*(T+1)) * ((K:ℝ)+2)^2

omit [DecidableRel G.Adj] in
lemma ends_bound (hm : IsMatching G M) (hT : 0 ≤ T) (B : Finset (Vert q d)) (K : ℕ) :
    ((ends G B K T M).card:ℝ) ≤
      (2 * B.card + 2*(T+1)) * skewTest K M := by
  unfold ends
  split
  · next h =>
    rw [skewTest,ite_eq_left h.1,mul_one]
    have he : (partnerFlags (B ∪ affected G B M) M).card ≤ B.card + (affected G B M).card :=
      card_image_le.trans (card_union_le _ _)
    have h' := Nat.cast_le (α := ℝ) |>.mpr he
    rw [Nat.cast_add] at h'
    linarith only [h',affected_le B hm,h.2]
  · rw [card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (skew_nonneg _ _)

lemma route_cost (hm : IsMatching G M) (hT : 0 ≤ T) (B : Finset (Vert q d)) (K : ℕ) :
    ((routes (ends G B K T M) (capped G K M) (capped G K M)).card:ℝ) ≤
      multiplicity B K T * skewTest K M := by
  rw [card_routes,Nat.cast_sum]
  refine (sum_le_size (L := ((K:ℝ)+2)^2) ?_).trans ?_
  · intro p _
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (capped_le (Nat.cast_nonneg K) M _) (capped_le (Nat.cast_nonneg K) M _)
      (Nat.cast_nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_right (ends_bound hm hT B K) (sq_nonneg _)).trans_eq ?_
    unfold multiplicity
    ring

theorem skew_transport (hx : 0 ≤ x) (hT : 0 ≤ T) (B : Finset (Vert q d)) (K : ℕ) :
    gibbsMean G x (fun M => ((starts G B K T M).card:ℝ)) ≤
      x * (multiplicity B K T * gibbsMean G x (skewTest K)) := by
  refine (link_transport hx (starts G B K T) (ends G B K T)
    (capped G K) (capped G K) ?_).trans ?_
  · intro M hm p hp
    unfold starts at hp
    split at hp
    · next hs =>
      obtain ⟨h,_,hc⟩ := survivor_link hm hp
      refine ⟨h,?_,h.mate_capped hm p.1 (Or.inl rfl) (survivor_end hm hp).2.2.2.1,
        h.mate_capped hm p.2 (Or.inr rfl) (survivor_end hm (swap_survivor hp)).2.2.2.1⟩
      rw [ends,ite_eq_left ⟨survivor_skew hm hp hs.1,
        h.selected_cost.trans (add_le_add_left hs.2 _)⟩]
      exact candidate_output (h.valid hm) hc link_mark
    · exact False.elim (notMem_empty _ hp)
  · refine mul_le_mul_of_nonneg_left ?_ hx
    rw [← mean_mul]
    exact mean_le G hx (fun _ hm => route_cost hm hT B K)

#print axioms skew_transport
end KiwiLean.R552.High
