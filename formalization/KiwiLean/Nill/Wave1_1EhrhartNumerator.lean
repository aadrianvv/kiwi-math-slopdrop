import KiwiLean.Nill.Wave1_1SimplexInclusionExclusion
import KiwiLean.Nill.Wave1_1NumeratorValuation

open Set Polynomial
open scoped Pointwise PowerSeries Polynomial
namespace KiwiLean.Wave1_1

variable {E I K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LinearOrder I] [Finite K]

omit [LinearOrder I] [FiniteDimensional ℝ E] [Finite K] in
noncomputable def countSeries (A : Module.Basis K ℝ E) (P : Set E) : ℝ⟦X⟧ :=
  PowerSeries.mk (fun n => (Nat.card {x : Submodule.span ℤ (range A) // (x:E) ∈ (n:ℝ) • P}:ℝ))

omit [LinearOrder I] in
theorem finite_lattice_points_of_bounded (A : Module.Basis K ℝ E) {S : Set E}
    (hS : Bornology.IsBounded S) :
    {x : Submodule.span ℤ (range A) | (x:E) ∈ S}.Finite := by
  let L := Submodule.span ℤ (range A)
  have : DiscreteTopology L.toAddSubgroup := by
    change DiscreteTopology L
    infer_instance
  have H : (S ∩ (L.toAddSubgroup : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hS inferInstance
  apply Set.Finite.of_finite_image (f := fun x : L => (x:E)) _ (Function.Injective.injOn Subtype.val_injective)
  exact H.subset (by rintro x ⟨y,hy,rfl⟩; exact ⟨hy,y.property⟩)

/-- The ordinary Ehrhart series of a full-dimensional lattice polytope
has numerator of degree at most its ambient dimension. This uses an
actual triangulation and handles dilation zero with the shared apex. -/
theorem lattice_polytope_series_numerator (v : I → E) (hv : Function.Injective v)
    (V : Finset I) (hn : V.Nonempty) (A : Module.Basis K ℝ E)
    (hA : ∀ i ∈ V, v i ∈ Submodule.span ℤ (range A))
    (hspan : vectorSpan ℝ (vertexHull v V) = ⊤) :
    ∃ P : ℝ[X], P.natDegree ≤ Module.finrank ℝ E ∧
      (P : ℝ⟦X⟧) = countSeries A (vertexHull v V) *
        (1 - PowerSeries.X)^(Module.finrank ℝ E + 1) := by
  classical
  obtain ⟨T,_,hT,hcover,hmeet⟩ := finite_hull_pulling_triangulation v hv V hn hspan
  let J := ↥(T.powerset.filter (·.Nonempty))
  let U (j : J) := j.val.inf' (Finset.mem_filter.mp j.property).2 id
  have hj (j : J) : j.val ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp j.property).1
  have hUn (j : J) : (U j).Nonempty := by
    refine ⟨V.min' hn,?_⟩
    apply (Finset.mem_inf' _).mpr
    intro S hS
    exact (hT S (hj j hS)).1
  have hUS (j : J) : ∃ S ∈ T, U j ⊆ S := by
    obtain ⟨S,hS⟩ := (Finset.mem_filter.mp j.property).2
    exact ⟨S,hj j hS,fun _ hx => (Finset.mem_inf' _).mp hx S hS⟩
  have hUV (j : J) : U j ⊆ V := by
    obtain ⟨S,hS,h⟩ := hUS j
    exact h.trans (hT S hS).2.1
  have hUI (j : J) : AffineIndependent ℝ (fun i : U j => v i) := by
    obtain ⟨S,hS,h⟩ := hUS j
    exact independent_on_finset_mono (hT S hS).2.2 h
  let d := Module.finrank ℝ E
  let dim (j : J) := (U j).card - 1
  let c (j : J) : ℝ := (-1)^(j.val.card+1)
  let L (j : J) := countSeries A (vertexHull v (U j))
  have hdim (j : J) : dim j ≤ d := by
    have H := (hUI j).card_le_finrank_succ
    rw [Fintype.card_coe] at H
    have hh := Submodule.finrank_mono
      (show vectorSpan ℝ (range (fun i : U j => v i)) ≤ (⊤ : Submodule ℝ E) from le_top)
    rw [finrank_top] at hh
    change (U j).card - 1 ≤ d
    omega
  have hx (j : J) : dim j + 1 = Fintype.card (U j) := by
    rw [Fintype.card_coe]
    have H := (hUn j).card_pos
    change (U j).card - 1 + 1 = (U j).card
    omega
  have hseries (j : J) : ∃ N : ℝ[X], N.natDegree ≤ dim j ∧
      (N : ℝ⟦X⟧) = L j * (1-PowerSeries.X)^(dim j+1) := by
    have : Nonempty (U j) := (hUn j).to_subtype
    obtain ⟨N,hN,hEq⟩ := intrinsic_simplex_series_numerator
      (fun i : U j => v i) A (hUI j) (fun i => hA _ (hUV j i.property))
    rw [← hx j] at hN hEq
    refine ⟨N,by omega,?_⟩
    have hR : range (fun i : U j => v i) = v '' (U j : Set I) := by
      ext x
      exact ⟨by rintro ⟨⟨i,hi⟩,rfl⟩; exact ⟨i,hi,rfl⟩,
        by rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩⟩
    rw [hR] at hEq
    exact hEq
  choose N hN hEq using hseries
  have hIE : countSeries A (vertexHull v V) =
      ∑ j : J, PowerSeries.C (c j) * L j := by
    ext n
    simp only [countSeries,L,PowerSeries.coeff_mk,map_sum,PowerSeries.coeff_C_mul]
    let M := Submodule.span ℤ (range A)
    let B (S : Finset I) : Set M := {x | (x:E) ∈ (n:ℝ) • vertexHull v S}
    have hfin (S : Finset I) : (B S).Finite := by
      apply finite_lattice_points_of_bounded A
      exact (((S.finite_toSet.image v).isCompact_convexHull ℝ).image (continuous_const_smul (n:ℝ))).isBounded
    have hU : B V = ⋃ S ∈ T, B S := by
      ext x
      change (x:E) ∈ (n:ℝ) • vertexHull v V ↔ x ∈ ⋃ S ∈ T, B S
      rw [hcover]
      simp only [mem_iUnion]
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨s,hy⟩ := mem_iUnion.mp hy
        obtain ⟨hs,hy⟩ := mem_iUnion.mp hy
        exact ⟨s,hs,⟨y,hy,he⟩⟩
      · rintro ⟨s,hs,⟨y,hy,he⟩⟩
        exact ⟨y,mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,hy⟩⟩,he⟩
    have hI (j : J) : (⋂ S ∈ j.val, B S) = B (U j) := by
      have hD := dilate_hull_intersection_family v hv T j.val (Finset.mem_filter.mp j.property).2
        (hj j) (fun S hS => (hT S hS).2.2) hmeet (fun S hS => (hT S hS).1) n
      ext x
      change x ∈ ⋂ S ∈ j.val, B S ↔ (x:E) ∈ (n:ℝ) • vertexHull v (U j)
      rw [← hD]
      simp [B]
    change ((B V).ncard : ℝ) = ∑ j : J, c j * ((B (U j)).ncard : ℝ)
    rw [hU,ncard_union_inclusion_exclusion T B hfin]
    simp only [hI,c]
    rfl
  obtain ⟨P,hP,he⟩ := numerator_degree_finite_sum (Finset.univ : Finset J) d dim c L N
    (fun j _ => hdim j) (fun j _ => hN j) (fun j _ => hEq j)
  rw [← hIE] at he
  exact ⟨P,hP,he⟩

#print axioms lattice_polytope_series_numerator
end KiwiLean.Wave1_1
