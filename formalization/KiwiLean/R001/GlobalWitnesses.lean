import KiwiLean.R001.FaceLocality
import KiwiLean.R001.PlacedIndex
import KiwiLean.Wave3_7Realization

/-! The one common rational polytope retains the exact lattice-spacing
witnesses carried by all its grafts, at the same time as its count identity. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Polynomial
noncomputable section

/-- Dimension of a face is unchanged by an integral affine chart. -/
theorem placed_face_finrank {J : Type*} (L : LatticeLinearEquiv J) (t : J → ℤ)
    (F : Set (J → ℝ)) :
    Module.finrank ℝ (affineSpan ℝ (L.place t '' F)).direction =
      Module.finrank ℝ (affineSpan ℝ F).direction := by
  let f := (L.place t).toAffineMap
  change Module.finrank ℝ (affineSpan ℝ (f '' F)).direction = _
  rw [← AffineSubspace.map_span f,AffineSubspace.map_direction]
  change Module.finrank ℝ ((affineSpan ℝ F).direction.map L.real.symm.toLinearMap) = _
  exact LinearEquiv.finrank_map_eq _ _

/-- For every graft and every closed exposed face strictly on the cap side
of its base, the common count realization has a matching exposed face
with identical dimension and identical lattice-span tests at all dilations. -/
theorem realize_requests_preserves_witnesses (d : ℕ) (grafts : List (GraftRequest (HostAxis d)))
    (cuts : List ℕ) (p : ℕ) (hp : 0 < p) (hm : ∀ m ∈ cuts, 0 < m) :
    ∃ (K : Set (HostAxis d → ℝ)) (B : ℚ[X]),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard:ℚ) = B.eval (k:ℚ) +
        (grafts.map fun g ↦ ((dilatedLattice k g.1).ncard:ℚ)).sum -
        (cuts.map fun m ↦ (Nat.card (StrictCut (Fintype.card (HostAxis d)) p (m*k)):ℚ)).sum) ∧
      (∀ i : Fin cuts.length, ∃ (L : LatticeLinearEquiv (HostAxis d)) (t : HostAxis d → ℤ),
        IsExposed ℝ K (L.place t '' graftSection (cutHeightOn (HostAxis d) p)
          (closedOrthant (HostAxis d)) (cuts.get i))) ∧
      Nonempty (RequestTrace grafts cuts p K) ∧
      ∀ i : Fin grafts.length,
        let D := (grafts.get i).2
        ∀ F : Set (HostAxis d → ℝ),
          IsExposed ℝ (graftCap D.height D.freeRegion D.baseHeight) F →
          IsClosed F → (∀ x ∈ F, D.height x < D.baseHeight) →
          ∃ E : Set (HostAxis d → ℝ), IsExposed ℝ K E ∧
            Module.finrank ℝ (affineSpan ℝ E).direction =
              Module.finrank ℝ (affineSpan ℝ F).direction ∧
            ∀ k : ℕ, (∃ z : HostAxis d → ℤ, castPoint z ∈ affineSpan ℝ
                ((fun x ↦ (k:ℝ) • x) '' E)) ↔
              (∃ z : HostAxis d → ℤ, castPoint z ∈ affineSpan ℝ
                ((fun x ↦ (k:ℝ) • x) '' F)) := by
  obtain ⟨K,B,L,t,hK,hcv,hi,hsite,hcuts,htrace,hB⟩ := realize_requests_with_charts d grafts cuts p hp hm
  refine ⟨K,B,hK,hcv,hi,hB,hcuts,htrace,?_⟩
  intro i
  dsimp only
  intro F hF hclosed hbelow
  let D := (grafts.get i).2
  let O := {x | chartHeight (L i) D.height x < chartLevel (L i) (t i) D.height D.baseHeight}
  have ho : IsOpen O := isOpen_lt (chartHeight (L i) D.height).continuous_of_finiteDimensional
    continuous_const
  have inside : (L i).place (t i) '' F ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    change chartHeight (L i) D.height ((L i).place (t i) x) < _
    rw [chartHeight_apply,chartLevel]
    exact add_lt_add_left (hbelow x hx) _
  exact ⟨(L i).place (t i) '' F,
    exposed_of_local_agreement hcv (placed_exposed (L i) (t i) hF)
      (placed_closed (L i) (t i) hclosed) ho inside (hsite i).symm,
    placed_face_finrank (L i) (t i) F, placed_span_index_iff (L i) (t i) F⟩

#print axioms placed_face_finrank
#print axioms realize_requests_preserves_witnesses
end
end KiwiLean.R001
