module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedCellStep

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

theorem bounded_objective_direction (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (L : V →ₗ[ℝ] ℝ) (hL : BddBelow (L '' cell a b)) {x d : V} (hx : x∈cell a b)
    (hn : L d < 0) : ∃ i, a i d < 0 := by
  by_contra H
  push Not at H
  obtain ⟨B,hB⟩ := hL
  let t := max 0 ((L x-B+1) / (-L d))
  have ht : 0 ≤ t := le_max_left _ _
  have hx' : x+t•d ∈ cell a b := by
    intro i
    rw [map_add,map_smul,smul_eq_mul]
    exact le_add_of_le_of_nonneg (hx i) (mul_nonneg ht (H i))
  have h := hB ⟨_,hx',rfl⟩
  have K : (L x-B+1) / (-L d) ≤ t := le_max_right _ _
  have K' := (div_le_iff₀ (neg_pos.mpr hn)).mp K
  rw [map_add,map_smul,smul_eq_mul] at h
  linarith

theorem descent_to_cell_vertex (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (pointed : ∀ d : V, (∀ i, a i d=0) → d=0)
    (L : V →ₗ[ℝ] ℝ) (hL : BddBelow (L '' cell a b)) (x : V) (hx : x∈cell a b) :
    ∃ y, isCellVertex a b y ∧ L y ≤ L x := by
  have H (s : Finset I) : ∀ y, y∈cell a b → (active a b y)ᶜ=s →
      ∃ z, isCellVertex a b z ∧ L z ≤ L y := by
    intro y hy he
    induction s using Finset.strongInduction generalizing y with
    | H s ih =>
      by_cases hv : isCellVertex a b y
      · exact ⟨y,hv,le_rfl⟩
      · have Hd : ¬ (∀ d : V, (∀ i∈active a b y, a i d=0) → d=0) := fun h => hv ⟨hy,h⟩
        push Not at Hd
        obtain ⟨d,hd,hd0⟩ := Hd
        have choose : ∃ D : V, (∀ i∈active a b y, a i D=0) ∧ L D ≤ 0 ∧ (∃ i, a i D < 0) := by
          rcases lt_trichotomy (L d) 0 with h | h | h
          · exact ⟨d,hd,h.le,bounded_objective_direction a b L hL hy h⟩
          · have HH : ¬ (∀ i, a i d=0) := fun h => hd0 (pointed d h)
            push Not at HH
            obtain ⟨i,hi⟩ := HH
            rcases lt_or_gt_of_ne hi with hi | hi
            · exact ⟨d,hd,h.le,i,hi⟩
            · exact ⟨-d,fun j hj => by rw [map_neg,hd j hj,neg_zero],
                by rw [map_neg,h,neg_zero], i,by rw [map_neg]; linarith⟩
          · have hn : L (-d)<0 := by rw [map_neg]; linarith
            exact ⟨-d,fun j hj => by rw [map_neg,hd j hj,neg_zero],hn.le,
              bounded_objective_direction a b L hL hy hn⟩
        obtain ⟨D,hD,hLD,hDneg⟩ := choose
        obtain ⟨t,ht,htx,hts⟩ := feasible_step_to_wall a b y D hy hD hDneg
        obtain ⟨v,hv,hv'⟩ := ih ((active a b (y+t•D))ᶜ) (he ▸ Finset.compl_ssubset_compl.mpr hts) (y+t•D) htx rfl
        refine ⟨v,hv,hv'.trans ?_⟩
        rw [map_add,map_smul,smul_eq_mul]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hLD)
  exact H _ x hx rfl

theorem minimize_at_cell_vertex (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (pointed : ∀ d : V, (∀ i, a i d=0) → d=0)
    (L : V →ₗ[ℝ] ℝ) (hL : BddBelow (L '' cell a b)) (hx : (cell a b).Nonempty) :
    ∃ y, isCellVertex a b y ∧ ∀ x∈cell a b, L y ≤ L x := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,_⟩ := descent_to_cell_vertex a b pointed L hL x hx
  let F := (finite_cell_vertices a b).toFinset
  have hFin : F.Nonempty := ⟨y,(Set.Finite.mem_toFinset (finite_cell_vertices a b)).mpr hy⟩
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image F L hFin
  refine ⟨u,(Set.Finite.mem_toFinset (finite_cell_vertices a b)).mp hu,?_⟩
  intro z hz
  obtain ⟨v,hv,hv'⟩ := descent_to_cell_vertex a b pointed L hL z hz
  exact (hm _ ((Set.Finite.mem_toFinset (finite_cell_vertices a b)).mpr hv)).trans hv'

#print axioms minimize_at_cell_vertex
end KiwiLean.Speyer.Structure.Cells
