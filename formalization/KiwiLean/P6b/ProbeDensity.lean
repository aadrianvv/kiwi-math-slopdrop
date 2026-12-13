import KiwiLean.P6b.TwoPartProjection
import KiwiLean.P6b.ProfileUpper
import KiwiLean.P6b.ThresholdBox

/-! Exact density accounting for any number of simultaneously returned vertices.
The diagonal block is measured in ordered nonedges, including the diagonal. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.TwoPart KiwiLean.P6b.Deletion Finset
open scoped Classical
noncomputable section

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  (G : SimpleGraph V) [DecidableRel G.Adj] (e : W ⊕ U ≃ V)

theorem split_card (e : W ⊕ U ≃ V) :
    (Fintype.card W : ℝ) = (Fintype.card V : ℝ) - Fintype.card U := by
  apply eq_sub_iff_add_eq.mpr
  have h : Fintype.card V = Fintype.card W + Fintype.card U :=
    (Fintype.card_congr e).symm.trans Fintype.card_sum
  exact_mod_cast h.symm

private theorem ordered_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ)^2 * density G = ∑ x, ∑ y, TightLaw.absent G x y := by
  rw [density_scaled]
  simp only [orderedMiss,← sum_boole,Fintype.sum_prod_type,TightLaw.absent]

private theorem split_sum (e : W ⊕ U ≃ V) (f : V → ℝ) :
    (∑ x, f x) = (∑ w, f (baseMap e w)) + (∑ u, f (returned e u)) := by
  rw [← e.sum_comp f,Fintype.sum_sum_type]
  rfl

def diagonalBlock : ℝ :=
  ∑ u, ∑ w, TightLaw.absent G (returned e u) (returned e w)

omit [Fintype V] [Fintype W] in
theorem diagonal_bounds :
    0 ≤ diagonalBlock G e ∧ diagonalBlock G e ≤ (Fintype.card U : ℝ)^2 := by
  have hh (u w : U) : TightLaw.absent G (returned e u) (returned e w) ∈ Set.Icc (0:ℝ) 1 := by
    unfold TightLaw.absent
    split <;> simp
  refine ⟨sum_nonneg fun u _ ↦ sum_nonneg fun w _ ↦ (hh u w).1,?_⟩
  calc
    _ ≤ ∑ _u : U, ∑ _w : U, (1:ℝ) :=
      sum_le_sum fun u _ ↦ sum_le_sum fun w _ ↦ (hh u w).2
    _ = _ := by simp [sq]

theorem split_density (hn : 0 < (Fintype.card V : ℝ)) :
    (Fintype.card W : ℝ)^2 * density (G.comap (baseMap e)) +
      2 * Fintype.card V * (∑ u, nonadjFrac G (returned e u)) =
    (Fintype.card V : ℝ)^2 * density G + diagonalBlock G e := by
  have hc : (∑ w, ∑ u, TightLaw.absent G (baseMap e w) (returned e u)) =
      ∑ u, ∑ w, TightLaw.absent G (returned e u) (baseMap e w) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
      simp only [TightLaw.absent,G.adj_comm]
  have hb : (Fintype.card W : ℝ)^2 * density (G.comap (baseMap e)) =
      ∑ x, ∑ y, TightLaw.absent G (baseMap e x) (baseMap e y) := by
    rw [ordered_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    by_cases h : G.Adj (baseMap e x) (baseMap e y) <;>
      simp [TightLaw.absent, SimpleGraph.comap, h]
  rw [hb,ordered_sum,split_sum e (fun x ↦ ∑ y, TightLaw.absent G x y)]
  simp only [nonadjFrac,← sum_div,split_sum e,sum_add_distrib,diagonalBlock]
  rw [hc]
  field_simp
  ring

theorem split_collision {I : Type} [Fintype I] [DecidableEq I] [Nonempty W]
    (c : W → I) (hind : ∀ x y, (G.comap (baseMap e)).Adj x y → c x ≠ c y)
    (hn : 0 < (Fintype.card V : ℝ)) {x : ℝ} (hd : density G ≤ x) :
    (∑ i, ((colorPart c i).card:ℝ)^2) +
      2 * Fintype.card V * (∑ u, nonadjFrac G (returned e u)) ≤
      x*(Fintype.card V:ℝ)^2 + (Fintype.card U : ℝ)^2 := by
  have h := collision_le_of_independent (G.comap (baseMap e)) c hind
  have hW : 0 < (Fintype.card W:ℝ) := by positivity
  have h' : (∑ i, ((colorPart c i).card:ℝ)^2) ≤
      (Fintype.card W:ℝ)^2 * density (G.comap (baseMap e)) := by
    rw [mul_comm,← div_le_iff₀ (sq_pos_of_pos hW),sum_div]
    simpa only [colorPart,partMass,div_pow] using h
  linarith only [h',split_density G e hn,(diagonal_bounds G e).2,
    mul_le_mul_of_nonneg_left hd (sq_nonneg (Fintype.card V:ℝ))]

#print axioms split_density
#print axioms split_collision
end
end KiwiLean.P6b.Fibers
