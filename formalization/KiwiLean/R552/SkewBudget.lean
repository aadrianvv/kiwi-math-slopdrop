import KiwiLean.R552.SkewTransport

/-!
# An unconditional expected budget for the imbalance probability

The selected-edge cutoff costs d E(h)/1000. All other exclusions
are additive losses. In particular no intersections of high-probability
events and no conditional assumptions on those events are needed.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Rounding Switch

variable {q d : ℕ} {M : State (Vert q d)}
    {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {B : Finset (Vert q d)} {K : ℕ} {ε x L : ℝ}

def limitH (G : SimpleGraph (Vert q d)) : ℝ := 1000 * edits G

lemma start_bound (hr : G.IsRegularOfDegree d) (hm : minimizes G (Equiv.refl _))
    (hd : 0 < d) (hb : 2*B.card ≤ d) (K : ℕ) (M : State (Vert q d)) :
    ((wrong G).card:ℝ) ≤
      (wrong G).card * skewTest K M + (d / 1000 : ℝ) * selectedCount G M +
      3 * ((starts G B K (limitH G) M).card:ℝ) +
      6 * (((lossRows G B M).card:ℝ) + (localLoss G B K M).card) := by
  have hh : 0 ≤ (d / 1000 : ℝ) * selectedCount G M := by unfold selectedCount; positivity
  have hs : 0 ≤ ((wrong G).card:ℝ) * skewTest K M :=
    mul_nonneg (Nat.cast_nonneg _) (skew_nonneg _ _)
  have he : 0 ≤ 6 * (((lossRows G B M).card:ℝ) + (localLoss G B K M).card) := by positivity
  unfold starts
  split
  · linarith only [hh,hs,many_survivors hr hm hb K M]
  · next hn =>
    rw [card_empty,Nat.cast_zero]
    by_cases h : Skew K M
    · rw [skewTest,ite_eq_left h,mul_one]
      linarith only [hh,he]
    · have hlt : limitH G < selectedCount G M := lt_of_not_ge (fun hu => hn ⟨h,hu⟩)
      have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
      have hu := mul_lt_mul_of_pos_right hlt hd'
      unfold limitH edits at hu
      rw [mul_assoc,div_mul_cancel₀ _ hd'.ne'] at hu
      linarith only [he,hs,hu]

lemma loss_mean (hr : G.IsRegularOfDegree d) (he : 0 ≤ ε)
    (hg : ∀ a ∉ B, load G a ≤ ε*d)
    (hx : 0 ≤ x) (hk : 0 < K) (hy : ∀ a, vacancyMean G x (G.neighborFinset a) ≤ L) :
    gibbsMean G x (fun M => ((lossRows G B M).card:ℝ)) ≤
      gibbsMean G x (freeLoad G) + B.card*L +
      ((x * (((B.card:ℝ) * (K+2:ℝ)) * vacancyMean G x B) +
        B.card * (1 + L + d * L / K)) +
        (B.card + 2*gibbsMean G x (selectedCount G)) * (ε*d+B.card)) := by
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have hm := mean_le G hx (fun _ hM => loss_bound hr hM he hg)
  simp_rw [mul_comm (_ + 2 * selectedCount G _) (ε*d+B.card)] at hm
  simp only [mean_add,mean_mul,mean_const G hx] at hm
  rw [mul_comm (_ + 2 * gibbsMean _ _ _) (ε*d+B.card)]
  exact hm.trans (add_le_add (add_le_add_right (bad_neighbors_mean hy B) _)
    (add_le_add_left (expected_bad_partners hr hx hk' hy B) _))

theorem skew_budget (hr : G.IsRegularOfDegree d) (hm : minimizes G (Equiv.refl _))
    (hd : 0 < d) (hb : 2*B.card ≤ d)
    (hx : 0 ≤ x) (K : ℕ) :
    ((wrong G).card:ℝ) ≤
      (wrong G).card * gibbsMean G x (skewTest K) +
      (d / 1000 : ℝ) * gibbsMean G x (selectedCount G) +
      3 * (x * (multiplicity B K (limitH G) * gibbsMean G x (skewTest K))) +
      6 * (gibbsMean G x (fun M => ((lossRows G B M).card:ℝ)) +
        gibbsMean G x (fun M => ((localLoss G B K M).card:ℝ))) := by
  have hh := mean_le G hx (fun M _ => start_bound hr hm hd hb K M)
  simp only [mean_add,mean_mul,mean_const G hx] at hh
  have ht : 0 ≤ limitH G := by unfold limitH edits; positivity
  exact hh.trans (add_le_add_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (skew_transport hx ht B K) (by norm_num)) _) _)

#print axioms loss_mean
#print axioms skew_budget
end KiwiLean.R552.High
