import KiwiLean.R404.TriangularOutermostReduction

/-! R404: replacing a test circuit by the selected exterior envelope
does not lose an attachment. This is a path statement about the
actual triangular cluster, not a monotonicity assumption on the
chosen hidden mass. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular.AnnularCandidate

variable {center : Site} {t : ℕ}

theorem selected_inside_contains_open (henv : ExteriorEnvelope center t)
    {ω : Config} {C D : AnnularCandidate center t}
    (hC : select center t ω = some C) (hD : D.IsOpen ω) :
    D.inside ⊆ C.inside := by
  obtain ⟨hc,hmax⟩ := select_some_spec hC
  by_contra hn
  obtain ⟨E,hInt,hBd⟩ := henv C D
  have he : E.IsOpen ω := by
    intro x hx
    rcases hBd hx with hb | ⟨hb,_⟩
    · exact hc hb
    · exact hD hb
  have hss : C.inside ⊂ E.inside := lt_of_le_not_ge
    (subset_union_left.trans hInt) (fun h => hn (subset_union_right.trans (hInt.trans h)))
  exact (not_lt_of_ge (hmax E he)) (score_lt_of_card_lt (Set.ncard_lt_ncard hss E.finite_inside))

/-- Even if two candidate boundaries differ, inclusion of their
discrete interiors supplies a vertex of the smaller circuit on or
within the larger one's boundary. Follow a lattice row from the
shared center and inspect the first exit edge of the smaller inside. -/
theorem exists_boundary_mem_inside_or_boundary {C D : AnnularCandidate center t}
    (hsub : D.inside ⊆ C.inside) :
    ∃ v ∈ D.boundary, v ∈ C.inside ∨ v ∈ C.boundary := by
  let y : Site := (center.1+(t : ℤ)+1,center.2)
  have hy : y ∉ boxAround center t := by
    rw [boxAround_eq_prod]
    intro h
    have hh : y.1 ≤ center.1+(t : ℤ) := h.1.2
    unfold y at hh
    omega
  have hjoin : Walk (univ : Set Site) center y := by
    have hh : center.1 ≤ y.1 := by unfold y; omega
    exact (walk_integer_row (l := center.1) (u := y.1) (T := {center.2})
      (Set.mem_singleton _) ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩).mono (subset_univ _)
  have hs : center ∈ D.inside := D.val.center_mem_inside D.property.1.1
  rcases hjoin.stay_or_first_exit hs with hstay | ⟨u,v,hu,huv,_,hv⟩
  · exact (hy (D.inside_subset_box hstay.target_mem.2)).elim
  · refine ⟨v,D.val.adjacent_leave_inside hu.target_mem.2 huv hv,?_⟩
    by_cases h : v ∈ C.inside
    · exact Or.inl h
    · exact Or.inr (C.val.adjacent_leave_inside (hsub hu.target_mem.2) huv h)

/-- An open connection from a test circuit to a site outside the box
automatically reaches the larger circuit. The available sites may be
restricted, for example to the region outside the small inner box
used in the independent arm-factor argument. -/
theorem walk_reaches_replacement {C D : AnnularCandidate center t}
    (hsub : D.inside ⊆ C.inside) {U : Set Site} (hD : D.boundary ⊆ U)
    {a z : Site} (ha : a ∈ D.boundary) (hz : z ∉ boxAround center t) (hattach : Walk U a z) :
    ∃ v ∈ C.boundary, Walk U z v := by
  obtain ⟨v,hv,hI | hC⟩ := exists_boundary_mem_inside_or_boundary hsub
  · have hw : Walk U z v := hattach.symm.trans ((D.val.walk_vertices ha hv).mono hD)
    rcases hw.symm.stay_or_first_exit hI with hstay | ⟨u,w,hu,huw,hw',hwn⟩
    · exact (hz (C.inside_subset_box hstay.target_mem.2)).elim
    · exact ⟨w,C.val.adjacent_leave_inside hu.target_mem.2 huw hwn,
        hw.trans ((hu.mono inter_subset_left).tail huw hw')⟩
  · exact ⟨v,hC,hattach.symm.trans ((D.val.walk_vertices ha hv).mono hD)⟩

theorem selected_boundary_reachable_of_test (henv : ExteriorEnvelope center t)
    {ω : Config} {D : AnnularCandidate center t} (hD : D.IsOpen ω)
    {U : Set Site} (hU : D.boundary ⊆ U)
    {a z : Site} (ha : a ∈ D.boundary) (hz : z ∉ boxAround center t) (hattach : Walk U a z) :
    ∃ C : AnnularCandidate center t, select center t ω = some C ∧
      ∃ v ∈ C.boundary, Walk U z v := by
  cases hsel : select center t ω with
  | none => exact ((select_none_iff.mp hsel) D hD).elim
  | some C =>
    exact ⟨C,rfl,walk_reaches_replacement (selected_inside_contains_open henv hsel hD) hU ha hz hattach⟩

#print axioms selected_inside_contains_open
#print axioms walk_reaches_replacement
#print axioms selected_boundary_reachable_of_test

end KiwiLean.R404.Triangular.AnnularCandidate
