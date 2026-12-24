import KiwiLean.P9a.ShiftedBound

/-! Initial dimension of the total-count recurrence. -/
namespace KiwiLean.P9a
open Set Wave2_6 Finset
noncomputable section

private theorem between_line {x y z : ZVec 1} (hl : x 0 < z 0) (hr : z 0 < y 0) :
    standardLattice z ∈ openSegment ℝ (standardLattice x) (standardLattice y) := by
  let a := (x 0 : ℝ)
  let b := (y 0 : ℝ)
  let t := (z 0 : ℝ)
  have h₁ : a < t := by unfold a t; exact_mod_cast hl
  have h₂ : t < b := by unfold t b; exact_mod_cast hr
  have hh : 0 < b-a := by linarith
  refine ⟨(b-t)/(b-a), (t-a)/(b-a), div_pos (by linarith) hh, div_pos (by linarith) hh, ?_, ?_⟩
  · rw [← add_div, show b-t+(t-a) = b-a by ring, div_self hh.ne']
  funext i
  rw [Subsingleton.elim i 0]
  change (b-t)/(b-a)*a + (t-a)/(b-a)*b = t
  field_simp
  ring

theorem line_vertices (P : Poly 1) : P.vertices.card ≤ 2 := by
  rcases P.pts.eq_empty_or_nonempty with hem | hne
  · exact (Finset.card_le_card P.vertices_sub).trans (by simp [hem])
  obtain ⟨x, hx, hmin⟩ := P.pts.exists_min_image (fun z ↦ z 0) hne
  obtain ⟨y, hy, hmax⟩ := P.pts.exists_max_image (fun z ↦ z 0) hne
  have inj : Function.Injective (fun z : ZVec 1 ↦ z 0) := by
    intro a b h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  have hs : P.vertices ⊆ {x,y} := by
    intro z hz
    have hp := P.vertices_sub hz
    rcases (hmin _ hp).eq_or_lt with he | hl
    · exact Finset.mem_insert.mpr (.inl (inj he).symm)
    rcases (hmax _ hp).eq_or_lt with he | hr
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (inj he)))
    have hh := ((P.mem_vertices _).mp hz).2 ((P.mem_hull _).mpr hx)
      ((P.mem_hull _).mpr hy) (between_line hl hr)
    exact (hl.ne (congrFun (standardLattice_injective hh) 0)).elim
  exact (Finset.card_le_card hs).trans Finset.card_le_two

theorem line_total : TotalBound 1 2 := by
  intro P
  have he : exponent 1 = 0 := by norm_num [exponent]
  rw [Nat.cast_one, he, Real.rpow_zero, mul_one]
  exact_mod_cast line_vertices P

#print axioms line_total
end
end KiwiLean.P9a
