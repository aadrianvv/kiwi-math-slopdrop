module

public import KiwiLean.P6a.Realizes

/-! Relating ordered sampling with replacement to unordered comparable pairs. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset

private theorem edge_count (V : Type) [Fintype V] [PartialOrder V]
    [DecidableRel (compGraph V).Adj] :
    #{ij : V × V | (compGraph V).Adj ij.1 ij.2} = 2 * comparisons V := by
  classical
  let A := univ.filter (fun ij : V × V => ij.1 < ij.2)
  let B := univ.filter (fun ij : V × V => ij.2 < ij.1)
  have he : univ.filter (fun ij : V × V => (compGraph V).Adj ij.1 ij.2) = A ∪ B := by
    ext; simp [A,B]
  have hd : Disjoint A B := by
    simp only [disjoint_left, A, B, mem_filter, mem_univ, true_and]
    exact fun _ h => not_lt_of_ge h.le
  have hh : B.card = A.card := by
    apply card_bij' (fun p _ => p.swap) (fun p _ => p.swap) <;> simp [A,B]
  rw [he,card_union_of_disjoint hd,hh,two_mul]
  rfl

theorem comp_density (V : Type) [Fintype V] [PartialOrder V] [Nonempty V]
    [DecidableRel (compGraph V).Adj] :
    density (compGraph V) = 1 - 2 * (comparisons V:ℝ)/(Fintype.card V:ℝ)^2 := by
  have h := card_filter_add_card_filter_not (s := univ)
    (fun ij : V × V => (compGraph V).Adj ij.1 ij.2)
  rw [edge_count,card_univ,Fintype.card_prod,← sq] at h
  unfold density
  rw [eq_sub_iff_add_eq,← add_div,div_eq_one_iff_eq (by positivity)]
  exact_mod_cast (add_comm ..).trans h

theorem compl_density (V : Type) [Fintype V] [PartialOrder V] [Nonempty V]
    [DecidableRel (compGraph V)ᶜ.Adj] :
    density (compGraph V)ᶜ = 1/(Fintype.card V:ℝ) + 2 * (comparisons V:ℝ)/(Fintype.card V:ℝ)^2 := by
  classical
  let A := univ.image (fun i : V => (i,i))
  let B := univ.filter (fun ij : V × V => (compGraph V).Adj ij.1 ij.2)
  have he : univ.filter (fun ij : V × V => ¬ (compGraph V)ᶜ.Adj ij.1 ij.2) = A ∪ B := by
    ext ⟨i,j⟩
    simp [SimpleGraph.compl_adj,A,B]
    tauto
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro ij hij
    obtain ⟨i,_,rfl⟩ := mem_image.mp hij
    simp [B]
  have hc : A.card = Fintype.card V := by
    unfold A
    rw [card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1),card_univ]
  unfold density
  rw [he,card_union_of_disjoint hd,hc,show B.card = _ from edge_count V]
  push_cast
  field_simp

end KiwiLean.P6a
