module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedNormalPartition

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

theorem bddBelow_image_lin_add {S : Set V} {L P : V →ₗ[ℝ] ℝ}
    (hL : BddBelow (L '' S)) (hP : BddBelow (P '' S)) : BddBelow ((L+P) '' S) := by
  obtain ⟨x,hx⟩ := hL
  obtain ⟨y,hy⟩ := hP
  refine ⟨x+y,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact add_le_add (hx ⟨v,hv,rfl⟩) (hy ⟨v,hv,rfl⟩)

theorem bddBelow_image_line_iff {S : Set V} (L P : V →ₗ[ℝ] ℝ)
    (hP : BddBelow (P '' S)) (hN : BddBelow ((-P) '' S)) :
    BddBelow ((L+P) '' S) ↔ BddBelow (L '' S) := by
  refine ⟨fun h => ?_,fun h => bddBelow_image_lin_add h hP⟩
  simpa only [add_neg_cancel_right] using bddBelow_image_lin_add h hN

theorem lex_partition_period (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (pointed : ∀ d : V, (∀ i, a i d=0) → d=0)
    (ch : (x : Vertices a b) → V ≃ₗ[ℝ] (↥(active a b x.val) → ℝ))
    (hc : ∀ x d j, ch x d j = a j.val d) (L T P : V →ₗ[ℝ] ℝ)
    (hT : ∀ (x : Vertices a b) j, T ((ch x).symm (celUnit j))≠0)
    (hn : (cell a b).Nonempty)
    (hP : BddBelow (P '' cell a b)) (hN : BddBelow ((-P) '' cell a b)) :
    (∑ x : Vertices a b, if ∀ j, lexPositive (L ((ch x).symm (celUnit j)))
      (T ((ch x).symm (celUnit j))) then (1:ℚ) else 0) =
    (∑ x : Vertices a b, if ∀ j, lexPositive ((L+P) ((ch x).symm (celUnit j)))
      (T ((ch x).symm (celUnit j))) then (1:ℚ) else 0) := by
  let J := (x : Vertices a b) × ↥(active a b x.val)
  let check (F : V →ₗ[ℝ] ℝ) (t : ℝ) :=
    ∀ x : Vertices a b, ∀ j, ((0 < (F+t•T) ((ch x).symm (celUnit j))) ↔
      lexPositive (F ((ch x).symm (celUnit j))) (T ((ch x).symm (celUnit j)))) ∧
      (F+t•T) ((ch x).symm (celUnit j))≠0
  have E (F : V →ₗ[ℝ] ℝ) : ∃ ε : ℝ, 0<ε ∧ ∀ t, 0<t → t<ε → check F t := by
    obtain ⟨ε,hε,hE⟩ := uniform_tilt_sign (Finset.univ : Finset J)
      (fun j => F ((ch j.1).symm (celUnit j.2))) (fun j => T ((ch j.1).symm (celUnit j.2)))
      (fun j _ => hT j.1 j.2)
    exact ⟨ε,hε,fun t ht hh x i => hE t ht hh ⟨x,i⟩ (Finset.mem_univ _)⟩
  obtain ⟨ε,hε,hE⟩ := E L
  obtain ⟨δ,hδ,hD⟩ := E (L+P)
  let t := min ε δ/2
  have ht : 0<t := div_pos (lt_min hε hδ) (by norm_num)
  have hh : t < min ε δ := by dsimp [t]; linarith [lt_min hε hδ]
  have CL := hE t ht (hh.trans_le (min_le_left _ _))
  have CP := hD t ht (hh.trans_le (min_le_right _ _))
  let B (F : V →ₗ[ℝ] ℝ) :=
    ∃ u : ℝ, 0<u ∧ BddBelow ((F+u•T) '' cell a b) ∧ check F u
  have A (F : V →ₗ[ℝ] ℝ) (C : check F t) :
      B F ↔ BddBelow ((F+t•T) '' cell a b) := by
    refine ⟨?_,fun h => ⟨t,ht,h,C⟩⟩
    rintro ⟨u,_,hB,h⟩
    obtain ⟨x,hx,hm⟩ := minimize_at_cell_vertex a b pointed (F+u•T) hB hn
    let y : Vertices a b := ⟨x,hx⟩
    have Hpos (j) : 0 < (F+u•T) ((ch y).symm (celUnit j)) :=
      lt_of_le_of_ne ((is_cell_min_iff_normal_coords a b hx.1 (ch y) (hc y) _).mp hm j)
        (Ne.symm (h y j).2)
    have hmin := (is_cell_min_iff_normal_coords a b hx.1 (ch y) (hc y) _).mpr
      (fun j => ((C y j).1.mpr ((h y j).1.mp (Hpos j))).le)
    exact ⟨(F+t•T) x,by rintro _ ⟨z,hz,rfl⟩; exact hmin z hz⟩
  have H : B L ↔ B (L+P) := by
    rw [A L CL,A (L+P) CP,add_right_comm L P (t•T)]
    exact (bddBelow_image_line_iff _ _ hP hN).symm
  rw [lex_partition_of_normals a b pointed ch hc L T hT hn,
    lex_partition_of_normals a b pointed ch hc (L+P) T hT hn]
  exact if_congr H rfl rfl

#print axioms lex_partition_period
end KiwiLean.Speyer.Structure.Cells
