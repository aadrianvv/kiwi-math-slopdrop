module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedTilt

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

abbrev Vertices (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) := {v : V // isCellVertex a b v}

noncomputable instance vertexFintype (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) : Fintype (Vertices a b) :=
  (finite_cell_vertices a b).fintype

theorem strict_normal_unique (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x : V} (_hx : x∈cell a b) (e : V ≃ₗ[ℝ] (↥(active a b x) → ℝ))
    (he : ∀ d j, e d j = a j.val d) (L : V →ₗ[ℝ] ℝ)
    (hL : ∀ j, 0 < L (e.symm (celUnit j))) {y : V} (hy : y∈cell a b)
    (hm : L y ≤ L x) : y=x := by
  apply sub_eq_zero.mp
  apply e.injective
  simp only [map_zero]
  have H := active_chart_objective e L (y-x)
  rw [map_sub] at H
  have Hn (j : ↥(active a b x)) : 0 ≤ e (y-x) j := by
    rw [he,map_sub]
    exact sub_nonneg.mpr (le_of_eq_of_le (Finset.mem_filter.mp j.property).2 (hy _))
  have hz : (∑ j, L (e.symm (celUnit j)) * e (y-x) j) = 0 := by
    refine le_antisymm (H ▸ sub_nonpos.mpr hm) ?_
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hL j).le (Hn j)
  have Z := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hL j).le (Hn j))).mp hz
  funext j
  exact (mul_eq_zero.mp (Z j (Finset.mem_univ _))).resolve_left (ne_of_gt (hL j))

theorem lex_partition_of_normals (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (pointed : ∀ d : V, (∀ i, a i d=0) → d=0)
    (ch : (x : Vertices a b) → V ≃ₗ[ℝ] (↥(active a b x.val) → ℝ))
    (hc : ∀ x d j, ch x d j = a j.val d)
    (L T : V →ₗ[ℝ] ℝ)
    (hT : ∀ (x : Vertices a b) j, T ((ch x).symm (celUnit j))≠0) (hn : (cell a b).Nonempty) :
    (∑ x : Vertices a b, if ∀ j, lexPositive (L ((ch x).symm (celUnit j)))
      (T ((ch x).symm (celUnit j))) then (1:ℚ) else 0) =
      if ∃ t : ℝ, 0 < t ∧ BddBelow ((L+t•T) '' cell a b) ∧
        ∀ x : Vertices a b, ∀ j, ((0 < (L+t•T) ((ch x).symm (celUnit j))) ↔
          lexPositive (L ((ch x).symm (celUnit j))) (T ((ch x).symm (celUnit j)))) ∧
          (L+t•T) ((ch x).symm (celUnit j))≠0
      then 1 else 0 := by
  let J := (x : Vertices a b) × ↥(active a b x.val)
  obtain ⟨ε,hε,hE⟩ := uniform_tilt_sign (Finset.univ : Finset J)
    (fun j => L ((ch j.1).symm (celUnit j.2))) (fun j => T ((ch j.1).symm (celUnit j.2)))
    (fun j _ => hT j.1 j.2)
  have tune (t : ℝ) (ht : 0<t) (htε : t<ε) (x : Vertices a b) (i : ↥(active a b x.val)) :
      ((0 < (L+t•T) ((ch x).symm (celUnit i))) ↔
        lexPositive (L ((ch x).symm (celUnit i))) (T ((ch x).symm (celUnit i)))) ∧
        (L+t•T) ((ch x).symm (celUnit i)) ≠ 0 :=
    hE t ht htε ⟨x,i⟩ (Finset.mem_univ _)
  split
  · next H =>
    obtain ⟨t,_,hB,h⟩ := H
    obtain ⟨x,hx,hm⟩ := minimize_at_cell_vertex a b pointed (L+t•T) hB hn
    let y : Vertices a b := ⟨x,hx⟩
    have Hpos (j) : 0 < (L+t•T) ((ch y).symm (celUnit j)) :=
      lt_of_le_of_ne ((is_cell_min_iff_normal_coords a b hx.1 (ch y) (hc y) _).mp hm j)
        (Ne.symm (h y j).2)
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
    · exact ite_eq_left (fun j => (h y j).1.mp (Hpos j))
    · intro z _ hzy
      apply ite_eq_right
      intro hz
      have hzmin := (is_cell_min_iff_normal_coords a b z.property.1 (ch z) (hc z) _).mpr
        (fun j => ((h z j).1.mpr (hz j)).le)
      exact hzy (Subtype.ext (strict_normal_unique a b hx.1 (ch y) (hc y) _ Hpos z.property.1
        (hzmin _ hx.1)))
  · next H =>
    apply Finset.sum_eq_zero
    intro x _
    apply ite_eq_right
    intro hx
    let t := ε/2
    have ht : 0<t := by dsimp [t]; positivity
    have hlt : t<ε := by dsimp [t]; linarith
    have hmin := (is_cell_min_iff_normal_coords a b x.property.1 (ch x) (hc x) _).mpr
      (fun j => ((tune t ht hlt x j).1.mpr (hx j)).le)
    exact H ⟨t,ht,⟨(L+t•T) x.val,by rintro _ ⟨y,hy,rfl⟩; exact hmin y hy⟩,tune t ht hlt⟩

#print axioms lex_partition_of_normals
end KiwiLean.Speyer.Structure.Cells
