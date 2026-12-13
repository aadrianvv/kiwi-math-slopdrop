import KiwiLean.R001.UpperIndex
import KiwiLean.R001.WedgeGenerators
import KiwiLean.R001.CutIndex

/-! The actual host assembly satisfies the abstract upper-index criterion.
The bound at each dimension uses only the denominators of sites whose new
generators can span a face of that dimension. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set
noncomputable section

variable {J : Type*} [Fintype J]

private def cutGenerators [Nonempty J] (p M : ℕ) (hp : 0 < p) (hM : 0 < M) :
    CapGenerators (graftSection (cutHeightOn J p) (closedOrthant J) M) (Fintype.card J - 1) p := by
  classical
  let T := range fun j ↦ rationalPoint (cutVertex J p M j)
  have he : graftSection (cutHeightOn J p) (closedOrthant J) M = convexHull ℝ T :=
    cutSection_hull J p M hp hM
  refine ⟨∅,T,by simpa using he,?_,?_⟩
  · have hh := cutSection_finrank (J := J) p M hp hM
    rw [he,affineSpan_convexHull] at hh
    exact hh.le
  · rintro _ ⟨j,rfl⟩
    refine ⟨fun i ↦ if j=i then (M:ℤ) else 0,?_⟩
    funext i
    have pn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    by_cases h : j=i
    · simp [castPoint,rationalPoint,cutVertex,h,Pi.smul_apply,smul_eq_mul]
      field_simp
    · simp [castPoint,rationalPoint,cutVertex,h,Pi.smul_apply,smul_eq_mul]

omit [Fintype J] in
theorem CapGenerators.top_subset {P : Set (J → ℝ)} {i p : ℕ} (h : CapGenerators P i p) :
    h.top ⊆ P := by
  intro x hx
  exact h.hull.symm ▸ subset_convexHull ℝ _ (Or.inr hx)

theorem requestedNeighborhood_closed (gs : List (GraftRequest J)) (cs : List ℕ) (p : ℕ)
    (L : Fin gs.length ⊕ Fin cs.length → LatticeLinearEquiv J)
    (t : Fin gs.length ⊕ Fin cs.length → J → ℤ)
    (s : Fin gs.length ⊕ Fin cs.length) : IsClosed (requestedNeighborhood gs cs p L t s) := by
  have ho : IsClosed (closedOrthant J) := by
    have eq : closedOrthant J = ⋂ j : J, {x : J → ℝ | 0 ≤ x j} := by ext x; simp [closedOrthant]
    rw [eq]
    exact isClosed_iInter (fun j ↦ isClosed_le continuous_const (continuous_apply j))
  cases s with
  | inl i =>
    apply placed_closed
    exact ho.inter (isClosed_le (gs.get i).2.height.continuous_of_finiteDimensional continuous_const)
  | inr i =>
    apply placed_closed
    exact ho.inter (isClosed_le (cutHeightOn J p).continuous_of_finiteDimensional continuous_const)

theorem trace_upper_index [Nonempty J]
    (gs : List (GraftRequest J)) (cs : List ℕ) (p : ℕ) (hp : 0 < p)
    (hcs : ∀ a ∈ cs, 0 < a) {K : Set (J → ℝ)} (trace : RequestTrace gs cs p K)
    (dim den : Fin gs.length → ℕ)
    (g : ∀ i, CapGenerators (gs.get i).1 (dim i) (den i))
    {F : Set (J → ℝ)} (hF : IsExposed ℝ K F) (hn : F.Nonempty) (k : ℕ)
    (hg : ∀ i, Module.finrank ℝ (affineSpan ℝ F).direction ≤ dim i → den i ∣ k)
    (hcut : ∀ _i : Fin cs.length, Module.finrank ℝ (affineSpan ℝ F).direction ≤ Fintype.card J - 1 → p ∣ k) :
    ∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F) := by
  classical
  let N := requestedNeighborhood gs cs p trace.chart trace.apex
  let P (i : Fin gs.length) := (trace.chart (.inl i)).place (trace.apex (.inl i)) ''
    graftCap (gs.get i).2.height (gs.get i).2.freeRegion (gs.get i).2.baseHeight
  let S (i : Fin cs.length) := (trace.chart (.inr i)).place (trace.apex (.inr i)) ''
    graftSection (cutHeightOn J p) (closedOrthant J) (cs.get i)
  let a (i : Fin gs.length) : CapGenerators (P i) (dim i) (den i) :=
    (show Nonempty (CapGenerators (P i) (dim i) (den i)) from by
      obtain ⟨L,t,e⟩ := (gs.get i).2.placement
      have hh : CapGenerators (graftCap (gs.get i).2.height
          (gs.get i).2.freeRegion (gs.get i).2.baseHeight) (dim i) (den i) :=
        e ▸ (g i).place L t
      exact ⟨hh.place (trace.chart (.inl i)) (trace.apex (.inl i))⟩).some
  let b (i : Fin cs.length) : CapGenerators (S i) (Fintype.card J - 1) p :=
    (cutGenerators p (cs.get i) hp (hcs _ (List.get_mem ..))).place
      (trace.chart (.inr i)) (trace.apex (.inr i))
  let W : Fin gs.length ⊕ Fin cs.length → Set (J → ℝ)
    | .inl i => (a i).top
    | .inr i => (b i).top
  let A := range (castPoint (J := J)) ∪ ⋃ s, W s
  have hK : GeneratedIn K A := by
    apply trace.generated A subset_union_left
    · intro i
      exact generatedIn_of_hull (a i).hull (union_subset
        (image_subset_range _ _ |>.trans subset_union_left)
        (fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨.inl i,hx⟩)))
    · intro i
      exact generatedIn_of_hull (b i).hull (union_subset
        (image_subset_range _ _ |>.trans subset_union_left)
        (fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨.inr i,hx⟩)))
  have hWN : ∀ s, W s ⊆ N s := by
    intro s
    cases s with
    | inl i => exact (a i).top_subset.trans (trace.cap_near i)
    | inr i =>
      apply (b i).top_subset.trans
      exact image_mono (fun _ hx ↦ ⟨hx.1,hx.2.le⟩)
  let dimAll := Sum.elim dim (fun _ : Fin cs.length ↦ Fintype.card J - 1)
  let denAll := Sum.elim den (fun _ : Fin cs.length ↦ p)
  refine upper_index_of_site_generators trace.integral trace.subset hK N W
    (requestedNeighborhood_closed gs cs p trace.chart trace.apex) trace.disjoint trace.keep hWN
    (fun x hx ↦ hx.2.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr (mem_iUnion.mp h)))
    dimAll denAll ?_ ?_ hF hn k ?_
  · rintro (i | i)
    · exact (a i).dim_le
    · exact (b i).dim_le
  · rintro (i | i)
    · exact (a i).clear
    · exact (b i).clear
  · rintro (i | i)
    · exact hg i
    · exact hcut i

#print axioms trace_upper_index
end
end KiwiLean.R001
