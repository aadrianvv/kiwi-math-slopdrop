import KiwiLean.R404.TriangularShortcutPackingLink

/-! R404 SHORTCUTS §3: exact termination at one scale, with a
bounded displacement budget and one unchanged pair of endpoints.
This repeatedly performs actual graph shortcuts rather than
assuming a shortened path already exists. -/

noncomputable section

open Set Relation Function SimpleGraph
open scoped Classical List

namespace KiwiLean.R404.Triangular

private theorem orderedListWithin_preserves_norm_bound {A B : List PhysicalPlane} {η M : ℝ}
    (h : OrderedListWithin A B η) (hM : ∀ z ∈ B, ‖z‖ ≤ M) :
    ∀ z ∈ A, ‖z‖ ≤ M+η := by
  obtain ⟨f,h₁,_,h₃⟩ := h
  intro z hz
  obtain ⟨i,hi,hez⟩ := List.getElem_of_mem hz
  have he : shortcutListPoint A i = z := by
    unfold shortcutListPoint
    rw [List.getElem?_eq_getElem hi,Option.getD_some,hez]
  have hB : shortcutListPoint B (f i) ∈ B := by
    unfold shortcutListPoint
    rw [List.getElem?_eq_getElem (h₁ i hi),Option.getD_some]
    exact List.getElem_mem (h₁ i hi)
  have hD := h₃ i hi
  rw [he,dist_eq_norm] at hD
  have hT := norm_add_le (z-shortcutListPoint B (f i)) (shortcutListPoint B (f i))
  rw [sub_add_cancel] at hT
  exact hT.trans (by linarith only [hD,hM _ hB])

theorem exists_equilateral_simplified_at_scale {ω : Config} {R W δ γ a η : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hη : 0 ≤ η) (hMesh : R⁻¹ ≤ a) (hηa : 2*η < a)
    (hGood : ω ∉ euclideanBadShortcutEvent R W δ γ (16*a) η)
    {x y : Site} (p : latticeWalkGraph.Walk x y) (hPath : p.IsPath)
    (hOpen : ∀ z ∈ p.support, z ∈ openSites ω)
    {n : ℕ} (hCap : euclideanPathPacking R a p ≤ n)
    (hNorm : ∀ z ∈ p.support, ‖scaledEquilateral R z‖ ≤ W-(n : ℝ)*η) :
    ∃ p' : latticeWalkGraph.Walk x y, p'.IsPath ∧ (∀ z ∈ p'.support, z ∈ openSites ω) ∧
      ¬EquilateralShortcutViolation R δ γ a p' ∧
      OrderedListWithin (p'.support.map (scaledEquilateral R)) (p.support.map (scaledEquilateral R)) ((n : ℝ)*η) := by
  induction n generalizing p with
  | zero =>
    have hBounds (z : Site) (hz : z ∈ p.support) : z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W := by
      exact ⟨hOpen z hz,by simpa only [Nat.cast_zero,zero_mul,sub_zero] using hNorm z hz⟩
    by_cases hV : EquilateralShortcutViolation R δ γ a p
    · obtain ⟨p',_,_,hh,_⟩ := exists_open_shortening_of_good_euclidean_config hR ha hη hMesh hηa hGood
        p hPath hBounds hV
      omega
    · exact ⟨p,hPath,hOpen,hV,by simpa only [Nat.cast_zero,zero_mul] using OrderedListWithin.refl _⟩
  | succ n ih =>
    by_cases hV : EquilateralShortcutViolation R δ γ a p
    · have hBounds (z : Site) (hz : z ∈ p.support) : z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W :=
        ⟨hOpen z hz,(hNorm z hz).trans (sub_le_self _ (mul_nonneg (by positivity) hη))⟩
      obtain ⟨q,hqPath,hqOpen,hqCap,hClose⟩ := exists_open_shortening_of_good_euclidean_config hR ha hη hMesh hηa
        hGood p hPath hBounds hV
      have hList : ∀ z ∈ p.support.map (scaledEquilateral R), ‖z‖ ≤ W-((n+1 : ℕ) : ℝ)*η := by
        intro z hz
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        exact hNorm u hu
      have hQ (z : Site) (hz : z ∈ q.support) : ‖scaledEquilateral R z‖ ≤ W-(n : ℝ)*η := by
        have H := orderedListWithin_preserves_norm_bound hClose hList _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
        push_cast at H
        linarith only [H]
      obtain ⟨r,hrPath,hrOpen,hrV,hrClose⟩ := ih q hqPath hqOpen (by omega) hQ
      refine ⟨r,hrPath,hrOpen,hrV,?_⟩
      simpa only [Nat.cast_succ,add_mul,one_mul] using hrClose.trans hClose
    · exact ⟨p,hPath,hOpen,hV,(OrderedListWithin.refl _).mono (by positivity)⟩

/-- Apply the uniform segment-count good event and the no-bad-
shortcut event at one scale. The budget nη is enough to keep the
whole simplification inside the enlarged window. -/
theorem exists_simplified_of_good_shortcut_events {ω : Config} {R W δ γ a η : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hη : 0 ≤ η) (hMesh : R⁻¹ ≤ a) (hηa : 2*η < a)
    {n : ℕ} (hGood : ω ∉ euclideanBadShortcutEvent R (W+(n : ℝ)*η) δ γ (16*a) η)
    (hCap : ω ∉ manyPhysicalWideIntervals R W a n)
    {x y : Site} (p : latticeWalkGraph.Walk x y) (hPath : p.IsPath)
    (hOpen : ∀ z ∈ p.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W) :
    ∃ p' : latticeWalkGraph.Walk x y, p'.IsPath ∧
      (∀ z ∈ p'.support, z ∈ openSites ω ∧ ‖scaledEquilateral R z‖ ≤ W+(n : ℝ)*η) ∧
      ¬EquilateralShortcutViolation R δ γ a p' ∧
      OrderedListWithin (p'.support.map (scaledEquilateral R)) (p.support.map (scaledEquilateral R)) ((n : ℝ)*η) := by
  obtain ⟨q,hqPath,hqOpen,hqV,hClose⟩ := exists_equilateral_simplified_at_scale hR ha hη hMesh hηa
    hGood p hPath (fun z hz => (hOpen z hz).1)
    (euclideanPathPacking_lt_of_no_manyPhysicalWideIntervals p hPath hOpen hCap).le
    (fun z hz => by rw [add_sub_cancel_right]; exact (hOpen z hz).2)
  have hList : ∀ z ∈ p.support.map (scaledEquilateral R), ‖z‖ ≤ W := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact (hOpen u hu).2
  exact ⟨q,hqPath,fun z hz => ⟨hqOpen z hz,
    orderedListWithin_preserves_norm_bound hClose hList _ (List.mem_map.mpr ⟨z,hz,rfl⟩)⟩,hqV,hClose⟩

#print axioms exists_equilateral_simplified_at_scale
#print axioms exists_simplified_of_good_shortcut_events

end KiwiLean.R404.Triangular
