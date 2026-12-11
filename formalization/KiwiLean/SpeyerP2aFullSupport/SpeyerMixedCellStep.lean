module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

def cell (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : Set V := {x | ∀ i, b i ≤ a i x}

noncomputable def active (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (x : V) : Finset I :=
  Finset.univ.filter (fun i => a i x=b i)

def isCellVertex (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (x : V) : Prop :=
  x∈cell a b ∧ ∀ d : V, (∀ i∈active a b x, a i d=0) → d=0

theorem finite_cell_vertices (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) :
    {x | isCellVertex a b x}.Finite := by
  apply Set.Finite.of_finite_image (f:=active a b) (Set.toFinite _)
  intro x hx y _ hxy
  have H := hx.2 (x-y) (fun i hi => by
    have Hx := (Finset.mem_filter.mp hi).2
    have Hy := (Finset.mem_filter.mp (hxy ▸ hi)).2
    rw [map_sub,Hx,Hy,sub_self])
  exact sub_eq_zero.mp H

theorem feasible_step_to_wall (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (x d : V) (hx : x∈cell a b)
    (hd : ∀ i∈active a b x, a i d=0)
    (hn : ∃ i, a i d < 0) :
    ∃ t : ℝ, 0 < t ∧ x+t•d∈cell a b ∧ active a b x ⊂ active a b (x+t•d) := by
  let T := Finset.univ.filter (fun i => a i d < 0)
  have hT : T.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let τ (i : I) := (a i x-b i)/(-a i d)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image T τ hT
  have hjd : a j d < 0 := (Finset.mem_filter.mp hj).2
  have hb : b j < a j x := lt_of_le_of_ne (hx j) (fun H => (ne_of_lt hjd)
    (hd _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.symm⟩)))
  have ht : 0 < τ j := div_pos (sub_pos.mpr hb) (neg_pos.mpr hjd)
  have eqj : a j (x+τ j • d) = b j := by
    rw [map_add,map_smul,smul_eq_mul]
    dsimp [τ]
    field_simp [ne_of_lt hjd]
    ring
  have hf : x+τ j • d ∈ cell a b := by
    intro i
    rw [map_add,map_smul,smul_eq_mul]
    by_cases H : a i d < 0
    · have hh := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
      change τ j ≤ (a i x-b i)/(-a i d) at hh
      have hh' := (le_div_iff₀ (neg_pos.mpr H)).mp hh
      linarith
    · exact le_add_of_le_of_nonneg (hx i) (mul_nonneg ht.le (le_of_not_gt H))
  refine ⟨τ j,ht,hf,Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩⟩
  · intro i hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by
      rw [map_add,map_smul,hd i hi,smul_zero,add_zero]
      exact (Finset.mem_filter.mp hi).2⟩
  · intro H
    exact (ne_of_lt hjd) (hd _ (H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,eqj⟩))

#print axioms feasible_step_to_wall
end KiwiLean.Speyer.Structure.Cells
