import KiwiLean.S0003.SliceCount
import KiwiLean.S0003.RegularOffsets

/-! The leading term counts d-fold intersections. All lower ranks
together cost at most the initial binomial sum through degree d−1. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def sections (F : α → V →L[ℝ] ℝ) (a : α → ℝ) (Q : Set V) (s : Finset α) (k : ℕ) :=
  ∑ t ∈ s.powersetCard k, flag (Q ∩ level F a t).Nonempty

def initial (d n : ℕ) : ℝ := ∑ k ∈ Finset.range d, (n.choose k:ℝ)

variable {F : α → V →L[ℝ] ℝ} {a : α → ℝ}

lemma sections_bound (F : α → V →L[ℝ] ℝ) (a : α → ℝ) (Q : Set V) (s : Finset α)
    (k : ℕ) : 0 ≤ sections F a Q s k ∧ sections F a Q s k ≤ s.card.choose k := by
  refine ⟨Finset.sum_nonneg fun _ _ => flag_nonneg _,?_⟩
  apply (Finset.sum_le_sum (s := s.powersetCard k)
    (fun t _ => flag_le (Q ∩ level F a t).Nonempty)).trans
  simp

variable [FiniteDimensional ℝ V]

lemma sections_zero (h : Regular F a) (Q : Set V) (s : Finset α) {k : ℕ}
    (l : Module.finrank ℝ V < k) : sections F a Q s k = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  apply flag_false
  intro p
  have B := section_rank h (p.mono inter_subset_right)
  rw [(Finset.mem_powersetCard.mp ht).2] at B
  exact l.not_ge B

lemma sections_formula [DecidableEq α] (h : Regular F a) {Q : Set V}
    (o : IsOpen Q) (c : Convex ℝ Q) (s : Finset α) :
    count F a Q s = ∑ k ∈ Finset.range (Module.finrank ℝ V+1), sections F a Q s k := by
  rw [count_formula _ _ h o c,Finset.sum_powerset]
  change (∑ k ∈ Finset.range (s.card+1), sections F a Q s k) = _
  rcases le_total s.card (Module.finrank ℝ V) with l|l
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ l))
    intro k _ h
    have e : s.card < k := by rw [Finset.mem_range] at h;omega
    rw [sections,Finset.powersetCard_eq_empty.mpr e,Finset.sum_empty]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ l))
  intro k _ m
  rw [Finset.mem_range] at m
  exact sections_zero h Q s (by omega)

theorem vertex_sandwich [DecidableEq α] (h : Regular F a) {Q : Set V}
    (o : IsOpen Q) (c : Convex ℝ Q) (s : Finset α) :
    sections F a Q s (Module.finrank ℝ V) ≤ count F a Q s ∧
    count F a Q s ≤ initial (Module.finrank ℝ V) s.card + sections F a Q s (Module.finrank ℝ V) := by
  rw [sections_formula h o c,Finset.sum_range_succ]
  exact ⟨le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => (sections_bound _ _ _ _ _).1),
    add_le_add (Finset.sum_le_sum fun _ _ => (sections_bound _ _ _ _ _).2) le_rfl⟩

end Arrangement
end KiwiLean.S0003
