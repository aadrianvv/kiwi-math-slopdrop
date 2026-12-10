import KiwiLean.Nill.Wave1_1ModelBoundary
import KiwiLean.Nill.Wave1_1ActualToric

open Set MeasureTheory
open scoped Pointwise
namespace KiwiLean.Wave1_1

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def ambientCount (A : Module.Basis K ℝ E) (F : Set E) (n : ℕ) : ℕ :=
  Nat.card {x : Submodule.span ℤ (range A) // (x:E) ∈ (n:ℝ) • F}

noncomputable def StandardFaceChart.model {A : Module.Basis K ℝ E} {P : Set E} {d : ℕ}
    (S : StandardFaceChart A P d) : StandardLatticeModel d (ambientCount A P) where
  vertices := S.V
  nonempty := S.nonempty
  fullSpan := S.fullSpan
  integral := S.verticesIntegral
  counts n := (S.counts _ n).trans (congrArg (fun F => ambientCount A F n) S.onto)


theorem standard_chart_facet_iff {A : Module.Basis K ℝ E} {P G : Set E} {d : ℕ}
    (S : StandardFaceChart A P (d+1)) :
    (∃ H ∈ facetFamily (convexHull ℝ (S.V : Set (Fin (d+1) → ℝ))),
      S.lift '' H = G) ↔
    IsExposed ℝ P G ∧ G.Nonempty ∧ exposedFaceRank G + 1 = d+2 := by
  let Q := convexHull ℝ (S.V : Set (Fin (d+1) → ℝ))
  have cls (H : Set (Fin (d+1) → ℝ)) :
      H ∈ facetFamily Q ↔ IsExposed ℝ Q H ∧ H.Nonempty ∧ exposedFaceRank H+1=d+2 := by
    constructor
    · rintro ⟨hn,hr,f,b,hf,rfl⟩
      refine ⟨?_,hn,?_⟩
      · rintro ⟨a,ha,hab⟩
        refine ⟨f.toContinuousLinearMap,?_⟩
        ext x
        change (x ∈ Q ∧ f x = b) ↔ x ∈ Q ∧ ∀ y ∈ Q, f y ≤ f x
        exact ⟨fun ⟨hx,he⟩ => ⟨hx,fun y hy => (hf y hy).trans_eq he.symm⟩,
          fun ⟨hx,hmax⟩ => ⟨hx,(hf x hx).antisymm (hab ▸ hmax a ha)⟩⟩
      · simp only [exposedFaceRank,ite_eq_left hn,Module.finrank_pi_fintype] at *
        simp at hr
        omega
    · rintro ⟨he,hn,hr⟩
      obtain ⟨f,b,hf,heq⟩ := exposed_normal_form he hn
      refine ⟨hn,?_,f.toLinearMap,b,hf,heq⟩
      simp only [exposedFaceRank,ite_eq_left hn] at hr
      simp
      omega
  constructor
  · rintro ⟨H,hH,rfl⟩
    obtain ⟨hf,hn,hr⟩ := (cls H).mp hH
    have hh := (affine_image_isExposed_iff S.lift S.inj).mpr hf
    rw [S.onto] at hh
    exact ⟨hh,hn.image _,
      (affine_image_face_rank S.lift S.inj H).symm ▸ hr⟩
  · rintro ⟨hG,hn,hr⟩
    let H := Q ∩ S.lift ⁻¹' G
    have hLift : S.lift '' H = G := by
      ext x
      refine ⟨?_,?_⟩
      · rintro ⟨y,hy,rfl⟩
        exact hy.2
      · intro hx
        obtain ⟨y,hy,he⟩ : x ∈ S.lift '' Q := S.onto.symm ▸ hG.subset hx
        exact ⟨y,⟨hy,by change S.lift y ∈ G; rwa [he]⟩,he⟩
    have hH : IsExposed ℝ Q H := (affine_image_isExposed_iff S.lift S.inj).mp (by rwa [hLift,S.onto])
    have hnH : H.Nonempty := by
      rw [← hLift] at hn
      exact hn.of_image
    refine ⟨H,(cls H).mpr ⟨hH,hnH,?_⟩,hLift⟩
    rwa [← affine_image_face_rank S.lift S.inj H,hLift]

/-- The chart boundary bound applies to all and only the actual
nonempty codimension-one faces, measured in their ambient lattice. -/
theorem ambient_chart_boundary {A : Module.Basis K ℝ E} {P : Set E} {d : ℕ}
    (S : StandardFaceChart A P (d+1)) (w : ℝ) (hw : 0 < w)
    (hwidth : ∀ l : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ,
      (∃ u : (Fin (d+1) → ℤ) →ₗ[ℤ] ℤ, Function.Surjective u ∧
        ∀ x : Fin (d+1) → ℤ, l (fun j => (x j:ℝ)) = (u x:ℝ)) →
      ∃ x ∈ convexHull ℝ (S.V : Set (Fin (d+1) → ℝ)),
        ∃ y ∈ convexHull ℝ (S.V : Set (Fin (d+1) → ℝ)), w ≤ l x-l y) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Set E)
      (B : ∀ i, StandardLatticeModel d (ambientCount A (F i))),
      Function.Injective F ∧
      (∀ G, (IsExposed ℝ P G ∧ G.Nonempty ∧ exposedFaceRank G+1=d+2) ↔ G ∈ range F) ∧
      (∑ i, (B i).vol) ≤ 2*(d+1)*(d+2)/w * S.model.vol := by
  classical
  obtain ⟨I,_,F,B,hInj,hAll,hBound⟩ := standard_model_boundary S.model w hw hwidth
  let G (i : I) := S.lift '' F i
  let C (i : I) : StandardLatticeModel d (ambientCount A (G i)) :=
    { vertices := (B i).vertices
      nonempty := (B i).nonempty
      fullSpan := (B i).fullSpan
      integral := (B i).integral
      counts := fun n => ((B i).counts n).trans (S.counts (F i) n) }
  refine ⟨I,inferInstance,G,C,?_,?_,hBound⟩
  · exact (Set.image_injective.mpr (affine_injective_of_linear_injective S.lift S.inj)).comp hInj
  · intro H
    rw [← standard_chart_facet_iff S]
    constructor
    · rintro ⟨D,hD,rfl⟩
      obtain ⟨i,hi⟩ := (hAll D).mp hD
      exact ⟨i,by change S.lift '' F i = _; rw [hi]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨F i,(hAll _).mpr ⟨i,rfl⟩,rfl⟩

#print axioms standard_chart_facet_iff
#print axioms ambient_chart_boundary
end KiwiLean.Wave1_1
