import KiwiLean.R552.DiscardRows

/-!
# Local cutoff for both free degrees and partner-block vacancy

Apply a first moment bound on a fixed set of directed candidates,
before seeing the matching or changing any labels.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Switch

variable {q d : ℕ} {a b : Vert q d} {M : State (Vert q d)}
    {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {B : Finset (Vert q d)} {ε K L x : ℝ}

def localLoss (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (B : Finset (Vert q d)) (K : ℝ) (M : State (Vert q d)) :=
  (candidates G B).filter fun p =>
    K < (freeDegree G M p.1:ℝ) ∨ K < partnerVacancy component p.1 M

lemma local_end {p : Vert q d × Vert q d} (hp : p ∈ directed G (shift B M))
    (ha : p.1 ∉ free M) (hh : p ∉ localLoss G B K M) :
    (freeDegree G M p.1:ℝ) ≤ K ∧ vacancyCount (component (mate M p.1)) M ≤ K := by
  have hn := not_or.mp (fun h => hh (mem_filter.mpr ⟨directed_candidate hp,h⟩))
  exact ⟨le_of_not_gt hn.1,by simpa only [partnerVacancy,ite_eq_right ha] using le_of_not_gt hn.2⟩

lemma local_cost (hk : 0 < K) (M : State (Vert q d)) :
    ((localLoss G B K M).card:ℝ) ≤
      (∑ p ∈ candidates G B, ((freeDegree G M p.1:ℝ) + partnerVacancy component p.1 M)) / K := by
  rw [le_div_iff₀ hk,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g := fun p => (freeDegree G M p.1:ℝ) +
    partnerVacancy component p.1 M) ?_) ?_
  · intro p hp
    rcases (mem_filter.mp hp).2 with h | h
    · exact h.le.trans (le_add_of_nonneg_right (partner_nonneg _ _ _))
    · exact h.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
      add_nonneg (Nat.cast_nonneg _) (partner_nonneg _ _ _)

lemma local_mean (hr : G.IsRegularOfDegree d) (hx : 0 ≤ x) (hk : 0 < K)
    (hL : 0 ≤ L) (hy : ∀ S : Finset (Vert q d), S.card ≤ 2*d → vacancyMean G x S ≤ L)
    (B : Finset (Vert q d)) :
    gibbsMean G x (fun M => ((localLoss G B K M).card:ℝ)) ≤
      (2 * (wrong G).card + 2 * B.card * d) * (L + (L+2)) / K := by
  have hm := mean_le G hx (fun M _ => local_cost (G := G) (B := B) hk M)
  rw [mean_div,mean_sum] at hm
  refine hm.trans (div_le_div_of_nonneg_right ?_ hk.le)
  refine (sum_le_size (L := L + (L+2)) ?_).trans
    (mul_le_mul_of_nonneg_right (candidates_le hr B) (by positivity))
  intro p _
  simp_rw [degree_eq_vacancy]
  rw [mean_add]
  exact add_le_add (hy _ (by rw [G.card_neighborFinset_eq_degree,hr.degree_eq]; omega))
    (mean_partner G hx hL component (fun a => hy _ (component_size a)) _)

lemma bad_neighbors_mean
    (hy : ∀ a, vacancyMean G x (G.neighborFinset a) ≤ L)
    (B : Finset (Vert q d)) :
    gibbsMean G x (badNeighbors G B) ≤ B.card * L := by
  unfold badNeighbors
  simp_rw [degree_eq_vacancy]
  rw [mean_sum]
  exact sum_le_size fun a _ => hy a

#print axioms local_mean
end KiwiLean.R552.High
