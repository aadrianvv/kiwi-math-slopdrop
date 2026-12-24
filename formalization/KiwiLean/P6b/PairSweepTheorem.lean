import KiwiLean.P6b.PairSweepBound
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! A graph with h pair constraints has normalized volume at most 1/(h+1). -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
theorem pairVolume_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    pairVolume G ≤ 1 / ((G.edgeFinset.card:ℝ)+1) := by
  classical
  suffices H : ∀ n : ℕ, ∀ (T : Type) [Fintype T] [DecidableEq T] (K : SimpleGraph T)
      [DecidableRel K.Adj], Fintype.card T = n →
      pairVolume K ≤ 1 / ((K.edgeFinset.card:ℝ)+1) by
    exact H (Fintype.card V) V G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ _ K _ hn
    by_cases h0 : n = 0
    · have hT : Fintype.card T = 0 := hn.trans h0
      let _ : IsEmpty T := Fintype.card_eq_zero_iff.mp hT
      have hK : K = ⊥ := by ext x; exact isEmptyElim x
      have hE : K.edgeFinset.card = 0 := by
        have hI : K.edgeSet = ∅ := by rw [hK]; simp
        have hset : K.edgeFinset = ∅ := by
          apply Finset.coe_injective
          simpa using hI
        simp [hset]
      simp only [hE,Nat.cast_zero,zero_add,div_one]
      refine le_of_tendsto_of_tendsto' (pairVolume_tendsto K) tendsto_const_nhds fun Z ↦ ?_
      simpa only [hT,pow_zero,div_one,Nat.cast_le_one] using (pairGrid_cube_bound K Z)
    have hT : Nonempty T := Fintype.card_pos_iff.mp (by omega)
    have hc (i : T) : Fintype.card (Remaining i) < n := by
      unfold Remaining
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,hn]
      omega
    have hu (i : T) : (dropVertex K i).edgeFinset.card = K.edgeFinset.card - K.degree i :=
      (K.card_edgeFinset_induce_compl_singleton i).trans (K.card_edgeFinset_deleteIncidenceSet i)
    have H (i : T) : pairVolume (dropVertex K i) ≤
        1 / ((K.edgeFinset.card:ℝ)+1-K.degree i) := by
      have HH := ih (Fintype.card (Remaining i)) (hc i) (Remaining i) (dropVertex K i) rfl
      rw [hu,Nat.cast_sub (K.degree_le_card_edgeFinset i),sub_add_eq_add_sub] at HH
      exact HH
    by_cases hG : ∀ i, ∃ j, K.Adj i j
    · have hnR : 0 < 2*(Fintype.card T:ℝ) := by
        have : 0 < Fintype.card T := by omega
        positivity
      refine (pairVolume_deletion K hT hG).trans ?_
      calc
        _ ≤ (∑ i, 1 / ((K.edgeFinset.card:ℝ)+1-K.degree i)) /
              (2*(Fintype.card T:ℝ)) :=
          div_le_div_of_nonneg_right (sum_le_sum (fun i _ ↦ H i)) hnR.le
        _ ≤ _ := by
          apply (div_le_iff₀ hnR).mpr
          rw [div_mul_eq_mul_div, one_mul]
          exact pair_charge_bound K (fun i ↦ (K.degree_pos_iff_exists_adj i).mpr (hG i))
    · push Not at hG
      obtain ⟨i,hi⟩ := hG
      rw [pairVolume_isolate K i hi]
      have hdeg : K.degree i = 0 := (K.degree_eq_zero i).mpr hi
      simpa [hdeg] using H i

#print axioms pairVolume_bound
end
end KiwiLean.P6b
