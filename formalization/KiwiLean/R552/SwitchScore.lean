import KiwiLean.R552.OccupancySlack

/-!
# A bounded-change matching switch score

For an arbitrary weight of an oriented triple, sum over all triples
(a,b,z) with a free and bz selected. Each insertion removes two free
vertices and changes only the two rows indexed by its own endpoints.
This Lipschitz bound will replace the random-pair averaging step.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {e : Sym2 V} (w : V → V → V → ℝ)

def row (M : Finset (Sym2 V)) (a b : V) :=
  ∑ z, if s(b,z) ∈ M then w a b z else 0

def score (M : Finset (Sym2 V)) :=
  ∑ a ∈ free M, ∑ b, row w M a b

variable {w} (hw : ∀ a b z, |w a b z| ≤ 2)
include hw

lemma row_bound (hM : IsMatching G M) (a b : V) : |row w M a b| ≤ 2 := by
  by_cases he : ∃ z, s(b,z) ∈ M
  · obtain ⟨z,hz⟩ := he
    rw [row,sum_eq_single_of_mem z (mem_univ _),ite_eq_left hz]
    · exact hw _ _ _
    · intro z' _ hne
      refine ite_eq_right ?_
      intro hz'
      have h := hM.eq_of_incident hz' hz (v := b) (by simp) (by simp)
      rcases Sym2.eq_iff.mp h with h | h
      · exact hne h.2
      · exact hne (h.2.trans h.1)
  · push Not at he
    simp [row,he]

private lemma column_bound (hM : IsMatching G M) (a : V) :
    |∑ b, row w M a b| ≤ (Fintype.card V : ℝ) * 2 := by
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  simpa only [card_univ,nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun b => |row w M a b|) 2 (fun b _ => row_bound hw hM a b)

private lemma column_change (hM : IsMatching G M) (hi : Insertable G M e) (a : V) :
    |(∑ b, row w (insert e M) a b) - ∑ b, row w M a b| ≤ 8 := by
  rw [← sum_sub_distrib,← sum_subset (subset_univ e.toFinset)]
  · refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have he := e.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet hi.1)
    refine le_trans (sum_le_card_nsmul _ _ 4 ?_) (by norm_num [he])
    intro b _
    refine (abs_sub _ _).trans ?_
    linarith [row_bound hw hM a b, row_bound hw (hi.isMatching hM) a b]
  · intro b _ hb
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro z _
    have hn : s(b,z) ≠ e := fun h => hb (Sym2.mem_toFinset.mpr (h ▸ Sym2.mem_iff.mpr (Or.inl rfl)))
    simp only [mem_insert,hn,false_or]

lemma score_insert (hM : IsMatching G M) (hi : Insertable G M e) :
    |score w (insert e M) - score w M| ≤ 12 * Fintype.card V := by
  have he : e.toFinset ⊆ free M := fun _ h => hi.2 (Sym2.mem_toFinset.mp h)
  let A := free M \ e.toFinset
  let f (a : V) := ∑ b, row w M a b
  let g (a : V) := ∑ b, row w (insert e M) a b
  have ha : |∑ a ∈ A, (g a - f a)| ≤ (Fintype.card V : ℝ)*8 := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_card_nsmul A _ 8 (fun a _ => column_change hw hM hi a)) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ A) (by norm_num)
  have hb : |∑ a ∈ e.toFinset, f a| ≤ 2 * ((Fintype.card V : ℝ)*2) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have hc := e.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet hi.1)
    refine le_trans (sum_le_card_nsmul _ _ _ (fun a _ => column_bound hw hM a)) ?_
    simp only [hc,nsmul_eq_mul,Nat.cast_ofNat,le_refl]
  rw [score,free_insert,score]
  change |(∑ a ∈ A, g a) - ∑ a ∈ free M, f a| ≤ _
  rw [← sum_sdiff he,← sub_sub,← sum_sub_distrib]
  exact (abs_sub _ _).trans (by change |∑ a ∈ A, (g a - f a)| + _ ≤ _; linarith)

theorem score_change {e' : Sym2 V} (hM : IsMatching G M)
    (hi : Insertable G M e) (hi' : Insertable G M e') :
    |score w (insert e M) - score w (insert e' M)| ≤ 24 * Fintype.card V := by
  have h := score_insert hw hM hi'
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ (score w M) _).trans (by linarith [score_insert hw hM hi])

#print axioms score_change
end KiwiLean.R552.Switch
