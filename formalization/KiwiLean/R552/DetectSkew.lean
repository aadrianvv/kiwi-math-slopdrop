import KiwiLean.R552.GapSites
import KiwiLean.R552.SkewBudget

/-!
# Detecting an imbalance in the graph derivative

Delete the selected edge from a clean site and mark the ordered
pair of its endpoints, so that insertion is the literal decoder.
Spoiled sites are charged in expectation, not by conditioning on
the event of an imbalance.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Switch

variable {q d : ℕ} {M : State (Vert q d)}
    {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {K : ℕ} {x : ℝ}

def witnesses (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj] (K : ℕ)
    (M : State (Vert q d)) :=
  if h : Skew K M then cleanSites G M h.choose else ∅

lemma witness_cost (hr : G.IsRegularOfDegree d) (hM : IsMatching G M) (K : ℕ) :
    (d:ℝ) * skewTest K M ≤
      ((witnesses G K M).card:ℝ) + (K+2:ℝ) + 2 * selectedCount G M + 4 * freeLoad G M := by
  by_cases h : Skew K M
  · rw [skewTest,ite_eq_left h,mul_one,witnesses,dite_eq_left h]
    refine (clean_lower hr hM h.choose).trans ?_
    have hh : (countSide h.choose M:ℝ) ≤ (K:ℝ)+2 := by exact_mod_cast h.choose_spec.1
    linarith only [hh]
  · have hf : 0 ≤ freeLoad G M := sum_nonneg fun a _ => load_nonneg G a
    rw [skewTest,ite_eq_right h,mul_zero]
    unfold selectedCount
    positivity

theorem witness_transport (hx : 0 ≤ x) (K : ℕ) :
    gibbsMean G x (fun M => ((witnesses G K M).card:ℝ)) ≤
      x * gibbsMean G x (boundedGapCount G (K+3)) := by
  refine marked_transport G hx (witnesses G K) (boundedGapPairs G (K+3))
    (fun N p => ⟨insert s(p.1,p.2) N,p.1⟩) ?_
  intro M hm u hu
  unfold witnesses at hu
  split at hu
  · next h =>
    obtain ⟨hc,hb,hne⟩ := h.choose_spec
    obtain ⟨he,hg⟩ := clean_gap hm hu hc hb hne
    refine ⟨M.erase s(u,mate M u),hm.mono (erase_subset _ _),⟨u,mate M u⟩,hg,?_,?_⟩
    · simp only [insert_erase he]
    · exact (card_erase_add_one he).symm
  · exact False.elim (notMem_empty _ hu)

theorem detect_skew (hr : G.IsRegularOfDegree d) (hx : 0 ≤ x) (K : ℕ) :
    (d:ℝ) * gibbsMean G x (skewTest K) ≤
      x * gibbsMean G x (boundedGapCount G (K+3)) + (K+2:ℝ) +
        2 * gibbsMean G x (selectedCount G) + 4 * gibbsMean G x (freeLoad G) := by
  have hh := mean_le G hx (fun _ hm => witness_cost hr hm K)
  simp only [mean_add,mean_mul,mean_const G hx] at hh
  linarith only [hh,witness_transport (G := G) hx K]

#print axioms witness_transport
#print axioms detect_skew
end KiwiLean.R552.High
