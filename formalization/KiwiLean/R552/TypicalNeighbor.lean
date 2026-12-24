import KiwiLean.R552.RowCut

/-!
# Most neighbors point back into the cut

Double-count incidences from N(a) to the complement of the cut.
This controls the number of failures of the nine-tenths criterion by
the local deficit, not by a uniform bound times the number of classes.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}

def missing (d : ℕ) (a w : V) : ℝ := ((G.neighborFinset w \ cut G d a).card : ℝ)

def fails (d : ℕ) (a : V) := (G.neighborFinset a).filter (fun w => (d:ℝ) ≤ 10*missing G d a w)

def Faces (d : ℕ) (a w : V) : Prop := Good G d w ∧ 10*missing G d a w < d

instance (d : ℕ) (a w : V) : Decidable (Faces G d a w) := by
  unfold Faces; infer_instance

lemma missing_count (a w : V) :
    missing G d a w = ∑ z ∈ univ \ cut G d a, if G.Adj z w then 1 else 0 := by
  rw [missing,sum_boole]
  congr 2
  ext z
  simp [G.adj_comm w z,and_comm]

lemma missing_total (hr : G.IsRegularOfDegree d) (a : V) :
    (∑ w ∈ G.neighborFinset a, missing G d a w) ≤ rowLoss G d a := by
  simp_rw [missing_count]
  rw [sum_comm]
  refine le_trans ?_ (loss_off G hr a (S := univ \ cut G d a) fun _ hz => (mem_sdiff.mp hz).2)
  apply le_of_eq
  refine sum_congr rfl fun z _ => ?_
  rw [sum_boole,common]
  congr 2
  ext w
  simp

lemma fails_budget (hr : G.IsRegularOfDegree d) (a : V) :
    (↑(fails G d a).card : ℝ) * d ≤ 10*rowLoss G d a := by
  have hh : (∑ _w ∈ fails G d a, (d:ℝ)) ≤ ∑ w ∈ fails G d a, 10 * missing G d a w :=
    sum_le_sum fun _ hw => (mem_filter.mp hw).2
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)) (missing_total G hr a)

lemma faces_of_not_fails {a w : V} (hw : w ∈ G.neighborFinset a) (hg : Good G d w)
    (hf : w ∉ fails G d a) : Faces G d a w :=
  ⟨hg,lt_of_not_ge (fun he => hf (mem_filter.mpr ⟨hw,he⟩))⟩

lemma fails_few (hr : G.IsRegularOfDegree d) (hd : 0 < (d:ℝ)) {a : V} (ha : Good G d a) :
    50 * (↑(fails G d a).card : ℝ) ≤ d := by
  apply le_of_mul_le_mul_right _ hd
  linarith [fails_budget G hr a,good_loss G hr hd ha]

lemma faces_overlap (hr : G.IsRegularOfDegree d) {a w : V} (hw : Faces G d a w) :
    9 * d < 10 * (↑(G.neighborFinset w ∩ cut G d a).card : ℝ) := by
  have hh : missing G d a w + (↑(G.neighborFinset w ∩ cut G d a).card : ℝ) = d := by
    rw [missing,← Nat.cast_add,card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree,hr.degree_eq]
  linarith [hw.2]

#print axioms missing_total
#print axioms fails_budget
end KiwiLean.R552.Rounding
