import KiwiLean.R404.TriangularShortcutAnnulusConvergence

/-! R404 SHORTCUTS §5 large-box reduction: an open surrounding
circuit reroutes every exterior excursion, whereas a closed one
forbids such excursions. Endpoints strictly inside the circuit
are unchanged. -/

noncomputable section

open Set Filter Function Relation MeasureTheory

namespace KiwiLean.R404.Triangular

theorem walk_in_filled_cycle_of_open_boundary {ω : Config} (C : LatticeCycle) (c : Site)
    (hC : C.vertices ⊆ openSites ω) {x y : Site}
    (hx : x ∈ C.inside c) (hy : y ∈ C.inside c) (h : Walk (openSites ω) x y) :
    Walk (openSites ω ∩ (C.inside c ∪ C.vertices)) x y := by
  classical
  let V := C.inside c ∪ C.vertices
  let U := openSites ω ∩ V
  let w := C.vertex 0
  have hw : w ∈ C.vertices := ⟨0,rfl⟩
  let f (z : Site) := if z ∈ V then z else w
  have hOn {z : Site} (hz : z ∈ V) : f z = z := ite_eq_left hz
  have hOff {z : Site} (hz : z ∉ V) : f z = w := ite_eq_right hz
  have hU (z : Site) (hz : z ∈ openSites ω) : f z ∈ U := by
    by_cases h : z ∈ V
    · rw [hOn h]
      exact ⟨hz,h⟩
    · rw [hOff h]
      exact ⟨hC hw,Or.inr hw⟩
  have hRimWithin : C.vertices ⊆ U := fun z hz => ⟨hC hz,Or.inr hz⟩
  have hAtRim {u v : Site} (he : adjacent u v) (hu : u ∈ V) (hv : v ∉ V) : u ∈ C.vertices := by
    rcases hu with hi|hr
    · exact (hv (Or.inr (C.adjacent_leave_inside hi he (fun h => hv (Or.inl h))))).elim
    · exact hr
  have hStep {u v : Site} (he : adjacent u v) (hu : u ∈ openSites ω) (hv : v ∈ openSites ω) :
      Walk U (f u) (f v) := by
    by_cases hu' : u ∈ V <;> by_cases hv' : v ∈ V
    · rw [hOn hu',hOn hv']
      exact (Walk.refl (show u ∈ U from ⟨hu,hu'⟩)).tail he ⟨hv,hv'⟩
    · rw [hOn hu',hOff hv']
      exact (C.walk_vertices (hAtRim he hu' hv') hw).mono hRimWithin
    · rw [hOff hu',hOn hv']
      exact (C.walk_vertices hw (hAtRim (adjacent_symm he) hv' hu')).mono hRimWithin
    · rw [hOff hu',hOff hv']
      exact Walk.refl (hRimWithin hw)
  have hW (z : Site) (hz : Walk (openSites ω) x z) : Walk U (f x) (f z) := by
    obtain ⟨H,hp⟩ := hz
    induction hp with
    | refl => exact Walk.refl (hU x H)
    | @tail a b ha he ih =>
      exact ih.trans (hStep he.1 (Walk.target_mem ⟨H,ha⟩) he.2)
  simpa only [hOn (Or.inl hx),hOn (Or.inl hy)] using hW y h

theorem walk_in_filled_cycle_of_closed_boundary {ω : Config} (C : LatticeCycle) (c : Site)
    (hC : Disjoint (openSites ω) C.vertices) {x y : Site}
    (hx : x ∈ C.inside c) (h : Walk (openSites ω) x y) :
    Walk (openSites ω ∩ (C.inside c ∪ C.vertices)) x y :=
  h.restrict_of_component (fun _ hz => Or.inl (C.inside_of_walk_disjoint_vertices hx hz hC))

theorem norm_scaledEquilateral_le_of_boxAround {R : ℝ} (hR : 0 < R) {n : ℕ} {u : Site}
    (hu : u ∈ boxAround 0 n) :
    ‖scaledEquilateral R u‖ ≤ 2*(n:ℝ)/R := by
  change latticeDist 0 u ≤ n at hu
  rw [latticeDist,sub_zero] at hu
  rw [norm_scaledEquilateral_eq hR]
  exact div_le_div_of_nonneg_right ((euclideanRadius_le_two_siteRadius u).trans
    (by exact_mod_cast Nat.mul_le_mul_left 2 hu)) hR.le

theorem siteRadius_le_two_R_norm_scaledEquilateral {R : ℝ} (hR : 0 < R) (u : Site) :
    (siteRadius u : ℝ) ≤ 2*(R*‖scaledEquilateral R u‖) := by
  rw [norm_scaledEquilateral_eq hR,← mul_div_assoc,mul_comm R,mul_div_cancel_right₀ _ hR.ne']
  exact latticeRadius_le_twice_euclidean u

theorem boundedShortcutConnection_of_monochrome_surrounding {R W : ℝ} (hR : 0 < R)
    {A B : Set PhysicalPlane} {ω : Config} {n : ℕ} (hn : 20 ≤ n) (hW : 2*(n:ℝ)/R ≤ W)
    (C : AnnularCandidate 0 n)
    (hA : ∀ x : Site, scaledEquilateral R x ∈ A → x ∈ boxAround 0 (n/4))
    (hB : ∀ y : Site, scaledEquilateral R y ∈ B → y ∈ boxAround 0 (n/4))
    (hColor : C.boundary ⊆ openSites ω ∨ Disjoint (openSites ω) C.boundary)
    (h : shortcutConnection R A B ω) :
    boundedShortcutConnection R W A B ω := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  have hI := C.inner_box_inside hn
  have hPath : Walk (openSites ω ∩ (C.inside ∪ C.boundary)) x y :=
    hColor.elim (fun h => walk_in_filled_cycle_of_open_boundary C.val 0 h (hI (hA x hx)) (hI (hB y hy)) hxy)
      (fun h => walk_in_filled_cycle_of_closed_boundary C.val 0 h (hI (hA x hx)) hxy)
  obtain ⟨w,hw,hBound⟩ := exists_simple_latticeGraphWalk_of_walk hPath
  refine ⟨x,y,hx,hy,w,hw,fun z hz => ⟨(hBound z hz).1,?_⟩⟩
  have hzBox : z ∈ boxAround 0 n := (hBound z hz).2.elim
    (fun h => C.inside_subset_box h) (fun h => C.boundary_subset_box h)
  exact (norm_scaledEquilateral_le_of_boxAround hR hzBox).trans hW

#print axioms walk_in_filled_cycle_of_open_boundary
#print axioms boundedShortcutConnection_of_monochrome_surrounding

end KiwiLean.R404.Triangular
