module

public import KiwiLean.Wave14_4Cross
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact boundary facets of the signed-coordinate cross-polytope. -/

@[expose] public section
namespace KiwiLean.Wave14_4

open Finset
open scoped BigOperators

/-- The vertices where a supporting affine function vanishes, with at least one outsider. -/
def ProperExposedLabels {r : ℕ} (x : ℤ → Fin r → ℝ) (V S : Facet) : Prop :=
  S ⊆ V ∧ S ≠ V ∧ ∃ (L : (Fin r → ℝ) →ₗ[ℝ] ℝ) (b : ℝ),
    ∀ v ∈ V, 0 ≤ L (x v) + b ∧ (v ∈ S ↔ L (x v) + b = 0)

/-- Labelled simplex facets with a complete list of maximal proper exposed vertex sets. -/
def AffineBoundaryRealization (r : ℕ) (F : FacetFamily) : Prop :=
  ∃ x : ℤ → Fin r → ℝ, Set.InjOn x (vertexLabels F : Set ℤ) ∧
    (∀ f ∈ F, f.card = r ∧ AffineIndependent ℝ (fun v : f => x v) ∧
      ProperExposedLabels x (vertexLabels F) f) ∧
    ∀ S, ProperExposedLabels x (vertexLabels F) S → ∃ f ∈ F, S ⊆ f

/-- In this criterion the listed facets are precisely the maximal proper exposed label sets. -/
theorem maximal_proper_exposed_iff {r : ℕ} {F : FacetFamily} {x : ℤ → Fin r → ℝ}
    (hfacets : ∀ f ∈ F, f.card = r ∧ ProperExposedLabels x (vertexLabels F) f)
    (hcover : ∀ S, ProperExposedLabels x (vertexLabels F) S → ∃ f ∈ F, S ⊆ f) (S : Facet) :
    S ∈ F ↔ ProperExposedLabels x (vertexLabels F) S ∧
      ∀ T, ProperExposedLabels x (vertexLabels F) T → S ⊆ T → T = S := by
  constructor
  · intro hs
    have hS := hfacets S hs
    refine ⟨hS.2, fun T ht hst => ?_⟩
    obtain ⟨f, hf, hTf⟩ := hcover T ht
    symm
    apply eq_of_subset_of_card_le hst
    exact (card_le_card hTf).trans_eq ((hfacets f hf).1.trans hS.1.symm)
  · rintro ⟨hs, hmax⟩
    obtain ⟨f, hf, hSf⟩ := hcover S hs
    rw [← hmax f (hfacets f hf).2 hSf]
    exact hf

/-- The facet obtained by independently choosing a positive or negative label for each axis. -/
def signChoiceFacet {r : ℕ} (start : ℕ) (σ : Fin r → Bool) : Facet :=
  univ.image (fun i : Fin r => signedLabel start i (σ i))

private theorem mem_signChoiceFacet {start r : ℕ} {σ : Fin r → Bool} {v : ℤ} :
    v ∈ signChoiceFacet start σ ↔ ∃ i : Fin r, v = signedLabel start i (σ i) := by
  simp [signChoiceFacet, eq_comm (a := v)]

private theorem signChoiceFacet_mem {r : ℕ} (start : ℕ) (σ : Fin r → Bool) :
    signChoiceFacet start σ ∈ signedFacets start r := by
  induction r with
  | zero =>
    simp [signChoiceFacet, signedFacets]
  | succ r ih =>
    let τ (i : Fin r) := σ i.castSucc
    let b := σ (Fin.last r)
    have he : signChoiceFacet start σ = insert (signedLabel start r b) (signChoiceFacet start τ) := by
      ext v
      rw [mem_signChoiceFacet, mem_insert, mem_signChoiceFacet]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inl (by simpa [b] using hi)
        | cast i => exact Or.inr ⟨i, hi⟩
      · rintro (h | ⟨i, hi⟩)
        · exact ⟨Fin.last r, by simpa [b] using h⟩
        · exact ⟨i.castSucc, hi⟩
    rw [he, signedFacets]
    have hs : insert (signedLabel start r b) (signChoiceFacet start τ) ∈
        coneFacets (signedFacets start r) (signedLabel start r b) :=
      mem_image.mpr ⟨signChoiceFacet start τ, ih τ, rfl⟩
    cases hb : b
    · exact mem_union_right _ (by simpa [hb, signedLabel] using hs)
    · exact mem_union_left _ (by simpa [hb, signedLabel] using hs)

private theorem signedLabel_mem_vertices {start r : ℕ} (i : Fin r) (b : Bool) :
    signedLabel start i b ∈ vertexLabels (signedFacets start r) := by
  refine mem_biUnion.mpr ⟨signChoiceFacet start (fun _ : Fin r => b),
    signChoiceFacet_mem .., mem_signChoiceFacet.mpr ⟨i, rfl⟩⟩

private theorem mem_vertices_signedLabel {start r : ℕ} {v : ℤ}
    (hv : v ∈ vertexLabels (signedFacets start r)) : ∃ i : Fin r, ∃ b : Bool, v = signedLabel start i b := by
  obtain ⟨f, hf, hvf⟩ := mem_biUnion.mp hv
  obtain ⟨σ, hσ⟩ := signedFacets_label_map hf
  obtain ⟨i, hi⟩ := (hσ v).mp hvf
  exact ⟨i, σ i, hi⟩

private theorem signedFacets_card {start r : ℕ} (hstart : 0 < start) {f : Facet}
    (hf : f ∈ signedFacets start r) : f.card = r := by
  obtain ⟨σ, hσ⟩ := signedFacets_label_map hf
  have he : f = signChoiceFacet start σ := by ext v; exact (hσ v).trans mem_signChoiceFacet.symm
  rw [he, signChoiceFacet, card_image_of_injective]
  · simp
  · intro i j h
    exact Fin.ext ((signedLabel_eq_iff hstart).mp h).1

private theorem crossPoint_injOn {start r : ℕ} (hstart : 0 < start) :
    Set.InjOn (crossPoint start r) (vertexLabels (signedFacets start r) : Set ℤ) := by
  intro v hv w hw h
  obtain ⟨i, b, rfl⟩ := mem_vertices_signedLabel hv
  obtain ⟨j, c, rfl⟩ := mem_vertices_signedLabel hw
  have he := congrFun h i
  simp only [crossPoint_apply hstart] at he
  by_cases hij : i = j
  · subst j
    rw [signedLabel_eq_iff hstart]
    cases b <;> cases c <;> simp_all [coordinateSign] <;> norm_num at he
  · have hji : j ≠ i := Ne.symm hij
    cases b <;> norm_num [hji, coordinateSign] at he

private theorem crossPoint_antipodal {start r : ℕ} (hstart : 0 < start) (i : Fin r) :
    crossPoint start r (signedLabel start i false) = -crossPoint start r (signedLabel start i true) := by
  ext j
  simp only [crossPoint_apply hstart, Pi.neg_apply]
  by_cases hij : i = j <;> simp [coordinateSign, hij]

private theorem exposed_no_antipodal {start r : ℕ} (hstart : 0 < start)
    {S : Facet} (hS : ProperExposedLabels (crossPoint start r) (vertexLabels (signedFacets start r)) S)
    (i : Fin r) :
    ¬ (signedLabel start i true ∈ S ∧ signedLabel start i false ∈ S) := by
  rintro ⟨hp, hn⟩
  obtain ⟨hSV, hproper, L, b, he⟩ := hS
  have hp0 := (he _ (hSV hp)).2.mp hp
  have hn0 := (he _ (hSV hn)).2.mp hn
  rw [crossPoint_antipodal hstart, map_neg] at hn0
  have hb : b = 0 := by linarith
  apply hproper
  refine subset_antisymm hSV ?_
  intro v hv
  obtain ⟨j, c, rfl⟩ := mem_vertices_signedLabel hv
  have hpj := (he _ (signedLabel_mem_vertices j true)).1
  have hnj := (he _ (signedLabel_mem_vertices j false)).1
  rw [crossPoint_antipodal hstart, map_neg] at hnj
  have hj : L (crossPoint start r (signedLabel start j true)) = 0 := by linarith
  apply (he _ hv).2.mpr
  cases c <;> simp [crossPoint_antipodal hstart, hj, hb]

private theorem exposed_subset_sign_choice {start r : ℕ} (hstart : 0 < start)
    {S : Facet} (hS : ProperExposedLabels (crossPoint start r) (vertexLabels (signedFacets start r)) S) :
    ∃ f ∈ signedFacets start r, S ⊆ f := by
  let σ (i : Fin r) := decide (signedLabel start i true ∈ S)
  refine ⟨signChoiceFacet start σ, signChoiceFacet_mem start σ, ?_⟩
  intro v hv
  obtain ⟨i, b, rfl⟩ := mem_vertices_signedLabel (hS.1 hv)
  apply mem_signChoiceFacet.mpr
  refine ⟨i, (signedLabel_eq_iff hstart).2 ⟨rfl, ?_⟩⟩
  cases b with
  | false =>
    exact (decide_eq_false (fun hp => exposed_no_antipodal hstart hS i ⟨hp, hv⟩)).symm
  | true => exact (decide_eq_true hv).symm

private theorem signedFacet_proper {start r : ℕ} (hstart : 0 < start) (hr : 0 < r)
    {f : Facet} (hf : f ∈ signedFacets start r) : f ≠ vertexLabels (signedFacets start r) := by
  obtain ⟨σ, hσ⟩ := signedFacets_label_map hf
  let i : Fin r := ⟨0, hr⟩
  have hn : signedLabel start i (!σ i) ∉ f := by
    intro hm
    obtain ⟨j, hj⟩ := (hσ _).mp hm
    obtain ⟨he, hb⟩ := (signedLabel_eq_iff hstart).mp hj
    have he' : i = j := Fin.ext he
    cases he'
    cases hx : σ i <;> simp [hx] at hb
  intro he
  exact hn (he ▸ signedLabel_mem_vertices i (!σ i))

private theorem signedFacets_exposed_data {start r : ℕ} (hstart : 0 < start) (hr : 0 < r)
    {f : Facet} (hf : f ∈ signedFacets start r) :
    f.card = r ∧ AffineIndependent ℝ (fun v : f => crossPoint start r v) ∧
      ProperExposedLabels (crossPoint start r) (vertexLabels (signedFacets start r)) f := by
  obtain ⟨hi, L, b, hz, hp⟩ := signedFacets_crossPoint hstart hf
  refine ⟨signedFacets_card hstart hf, hi, fun v hv => mem_biUnion.mpr ⟨f, hf, hv⟩,
    signedFacet_proper hstart hr hf, L, b, ?_⟩
  intro v hv
  by_cases hm : v ∈ f
  · simp [hm, hz v hm]
  · have h := hp v hv hm
    exact ⟨h.le, iff_of_false hm h.ne'⟩

/-- The signed facet list is complete for the explicit signed unit-vector configuration. -/
theorem signedFacets_affine_boundary {start r : ℕ} (hstart : 0 < start) (hr : 0 < r) :
    AffineBoundaryRealization r (signedFacets start r) :=
  ⟨crossPoint start r, crossPoint_injOn hstart, fun _ hf => signedFacets_exposed_data hstart hr hf,
    fun _ hS => exposed_subset_sign_choice hstart hS⟩

/-- The initial Lambda member has exactly the signed-coordinate boundary facets. -/
theorem lambda_initial_cross_boundary (d : ℕ) :
    AffineBoundaryRealization (d+1) (lambdaFacets d (d+1)) := by
  rw [lambda_initial_cross]
  exact signedFacets_affine_boundary (by decide) (by omega)

#print axioms maximal_proper_exposed_iff
#print axioms lambda_initial_cross_boundary


open Set

private theorem hull_affine_nonneg {r : ℕ} {A : Set (Fin r → ℝ)}
    (L : (Fin r → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) (h : ∀ y ∈ A, 0 ≤ L y + b) :
    ∀ y ∈ convexHull ℝ A, 0 ≤ L y + b := by
  have hs : A ⊆ L ⁻¹' Ici (-b) := fun y hy => by
    change -b ≤ L y
    linarith [h y hy]
  intro y hy
  have hh : -b ≤ L y := convexHull_min hs ((convex_Ici _).linear_preimage L) hy
  linarith

/-- A supporting hyperplane intersects a finite-point hull in exactly the hull of the
generators lying on that hyperplane. -/
private theorem hull_affine_zero {r : ℕ} {A : Set (Fin r → ℝ)}
    (L : (Fin r → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) (h : ∀ y ∈ A, 0 ≤ L y + b) :
    convexHull ℝ {y ∈ A | L y + b = 0} = {y ∈ convexHull ℝ A | L y + b = 0} := by
  classical
  apply Set.Subset.antisymm
  · have he : {y ∈ convexHull ℝ A | L y + b = 0} =
        convexHull ℝ A ∩ L ⁻¹' {-b} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hy, hz⟩
        exact ⟨hy, by linarith⟩
      · rintro ⟨hy, hz⟩
        exact ⟨hy, by linarith⟩
    rw [he]
    apply convexHull_min _ ((convex_convexHull ℝ A).inter ((convex_singleton _).linear_preimage L))
    rintro y ⟨hy, hz⟩
    refine ⟨subset_convexHull ℝ A hy, ?_⟩
    change L y = -b
    linarith
  · rintro y ⟨hy, hz⟩
    obtain ⟨ι, _, w, z, hw, hw₁, hs, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hy
    have he : ∑ i, w i * (L (z i) + b) = 0 := by
      calc
        _ = L (∑ i, w i • z i) + (∑ i, w i) * b := by
          simp only [mul_add, sum_add_distrib, map_sum, map_smul, smul_eq_mul, sum_mul]
        _ = 0 := by rw [hsum, hw₁, one_mul, hz]
    have hn (i : ι) : 0 ≤ w i * (L (z i) + b) := mul_nonneg (hw i) (h _ (hs i))
    let T : Finset ι := univ.filter fun i => w i ≠ 0
    have hT (i : T) : w i.val ≠ 0 := (mem_filter.mp i.property).2
    have hfilter {M : Type} [AddCommMonoid M] (f : ι → M) (hf : ∀ i, w i = 0 → f i = 0) :
        ∑ i : T, f i.val = ∑ i, f i := by
      rw [Finset.univ_eq_attach, Finset.sum_attach]
      apply sum_subset (subset_univ _)
      intro i _ hi
      apply hf
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ _, hn⟩)
    refine mem_convexHull_of_exists_fintype (fun i : T => w i.val) (fun i : T => z i.val)
      (fun i => hw i.val) ((hfilter w (fun _ h' => h')).trans hw₁) ?_ ?_
    · intro i
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp he i.val (mem_univ _)
      exact ⟨hs i.val, (mul_eq_zero.mp hh).resolve_left (hT i)⟩
    · exact (hfilter (fun i => w i • z i) (fun _ hw' => by rw [hw', zero_smul])).trans hsum

private theorem hull_affine_exposed {r : ℕ} {A : Set (Fin r → ℝ)}
    (L : (Fin r → ℝ) →ₗ[ℝ] ℝ) (b : ℝ) (h : ∀ y ∈ A, 0 ≤ L y + b) :
    IsExposed ℝ (convexHull ℝ A) (convexHull ℝ {y ∈ A | L y + b = 0}) := by
  rw [hull_affine_zero L b h]
  rintro ⟨p, hp, hp₀⟩
  let M : (Fin r → ℝ) →L[ℝ] ℝ := (-L).toContinuousLinearMap
  refine ⟨M, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hy₀⟩
    refine ⟨hy, fun z hz => ?_⟩
    change - L z ≤ - L y
    linarith [hull_affine_nonneg L b h z hz]
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, ?_⟩
    have hm := hmax p hp
    change - L p ≤ - L y at hm
    linarith [hull_affine_nonneg L b h y hy]

private theorem ProperExposedLabels.hull_face {r : ℕ} {x : ℤ → Fin r → ℝ}
    {V S : Facet} (hS : ProperExposedLabels x V S) :
    IsExposed ℝ (convexHull ℝ (x '' (V : Set ℤ))) (convexHull ℝ (x '' (S : Set ℤ))) ∧
      convexHull ℝ (x '' (S : Set ℤ)) ≠ convexHull ℝ (x '' (V : Set ℤ)) := by
  obtain ⟨hsub, hproper, L, b, he⟩ := hS
  have hzero : x '' (S : Set ℤ) =
      {y ∈ x '' (V : Set ℤ) | L y + b = 0} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hsub hv, rfl⟩, (he v (hsub hv)).2.mp hv⟩
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨v, (he v hv).2.mpr hz, rfl⟩
  have hn : ∀ y ∈ x '' (V : Set ℤ), 0 ≤ L y + b := by
    rintro _ ⟨v, hv, rfl⟩
    exact (he v hv).1
  rw [hzero]
  refine ⟨hull_affine_exposed L b hn, ?_⟩
  intro heq
  apply hproper
  refine subset_antisymm hsub (fun v hv => (he v hv).2.mpr ?_)
  have hx : x v ∈ convexHull ℝ {y ∈ x '' (V : Set ℤ) | L y + b = 0} :=
    heq ▸ subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  rw [hull_affine_zero L b hn] at hx
  exact hx.2

private theorem proper_exposed_face_of_hull {r : ℕ} {x : ℤ → Fin r → ℝ}
    {V : Facet} {H : Set (Fin r → ℝ)} (hne : H.Nonempty)
    (hH : H ≠ convexHull ℝ (x '' (V : Set ℤ)))
    (he : IsExposed ℝ (convexHull ℝ (x '' (V : Set ℤ))) H) :
    ∃ S, ProperExposedLabels x V S ∧ H = convexHull ℝ (x '' (S : Set ℤ)) := by
  classical
  obtain ⟨l, hl⟩ := he hne
  obtain ⟨p, hp⟩ := hne
  have hmax := hl ▸ hp
  let L := -l.toLinearMap
  let b := l p
  let S := V.filter (fun v => L (x v) + b = 0)
  have hn (y) (hy : y ∈ convexHull ℝ (x '' (V : Set ℤ))) : 0 ≤ L y + b := by
    change 0 ≤ -l y + l p
    linarith [hmax.2 y hy]
  have hzero : x '' (S : Set ℤ) = {y ∈ x '' (V : Set ℤ) | L y + b = 0} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hV, hz⟩ := mem_filter.mp hv
      exact ⟨⟨v, hV, rfl⟩, hz⟩
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨v, mem_filter.mpr ⟨hv, hz⟩, rfl⟩
  have hsection : H = convexHull ℝ (x '' (S : Set ℤ)) := by
    rw [hzero, hull_affine_zero L b (fun y hy => hn y (subset_convexHull ℝ _ hy)), hl]
    ext y
    constructor
    · rintro ⟨hy, hm⟩
      refine ⟨hy, ?_⟩
      change -l y + l p = 0
      linarith [hm p hmax.1, hmax.2 y hy]
    · rintro ⟨hy, hz⟩
      refine ⟨hy, fun z hz' => ?_⟩
      change -l y + l p = 0 at hz
      linarith [hmax.2 z hz']
  refine ⟨S, ⟨filter_subset _ _, ?_, L, b, ?_⟩, hsection⟩
  · intro hs
    exact hH (by simpa [hs] using hsection)
  · intro v hv
    exact ⟨hn _ (subset_convexHull ℝ _ ⟨v, hv, rfl⟩), by simp [S, hv]⟩

/-- An exact labelled convex-hull boundary, expressed using Mathlib's exposed faces. -/
def ConvexBoundaryRealization (r : ℕ) (F : FacetFamily) : Prop :=
  ∃ x : ℤ → Fin r → ℝ,
    let V := (vertexLabels F : Set ℤ)
    let P := convexHull ℝ (x '' V)
    Set.InjOn x V ∧ affineSpan ℝ P = ⊤ ∧ P.extremePoints ℝ = x '' V ∧
      (∀ f ∈ F, f.card = r ∧ AffineIndependent ℝ (fun v : f => x v) ∧
        let Q := convexHull ℝ (x '' (f : Set ℤ))
        IsExposed ℝ P Q ∧ Q ≠ P) ∧
      ∀ H : Set (Fin r → ℝ), H ≠ P → IsExposed ℝ P H →
        ∃ f ∈ F, H ⊆ convexHull ℝ (x '' (f : Set ℤ))


/-- The specified simplex hulls are precisely the maximal proper exposed faces. -/
theorem ConvexBoundaryRealization.maximal_faces {r : ℕ} {F : FacetFamily}
    (h : ConvexBoundaryRealization r F) :
    ∃ x : ℤ → Fin r → ℝ,
      let P := convexHull ℝ (x '' (vertexLabels F : Set ℤ))
      ∀ H : Set (Fin r → ℝ),
        (H ≠ P ∧ IsExposed ℝ P H ∧
          ∀ Q, Q ≠ P → IsExposed ℝ P Q → H ⊆ Q → Q = H) ↔
        ∃ f ∈ F, H = convexHull ℝ (x '' (f : Set ℤ)) := by
  obtain ⟨x, hi, _, hvertices, hfacets, hcomplete⟩ := h
  let V := (vertexLabels F : Set ℤ)
  let P := convexHull ℝ (x '' V)
  let G (f : Facet) := convexHull ℝ (x '' (f : Set ℤ))
  have hsub (f) (hf : f ∈ F) : (f : Set ℤ) ⊆ V := fun v hv => mem_biUnion.mpr ⟨f, hf, hv⟩
  have hreflect {f g : Facet} (hf : f ∈ F) (hg : g ∈ F) (hfg : G f ⊆ G g) : f ⊆ g := by
    intro v hv
    have hxV : x v ∈ x '' V := ⟨v, hsub f hf hv, rfl⟩
    have hxP : x v ∈ P.extremePoints ℝ := hvertices ▸ hxV
    have hxG : x v ∈ G g := hfg (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
    have hGP : G g ⊆ P := convexHull_mono (Set.image_mono (hsub g hg))
    have hxext : x v ∈ (G g).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset hGP ⟨hxG, hxP⟩
    obtain ⟨w, hw, he⟩ := extremePoints_convexHull_subset hxext
    have hvw := hi (hsub g hg hw) (hsub f hf hv) he
    rwa [hvw] at hw
  refine ⟨x, fun H => ?_⟩
  constructor
  · rintro ⟨hne, hex, hmax⟩
    obtain ⟨f, hf, hsub⟩ := hcomplete H hne hex
    obtain ⟨_, _, hfE, hfN⟩ := hfacets f hf
    exact ⟨f, hf, (hmax (G f) hfN hfE hsub).symm⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hcard, _, hfE, hfN⟩ := hfacets f hf
    refine ⟨hfN, hfE, fun Q hne hex hsubQ => ?_⟩
    obtain ⟨g, hg, hQg⟩ := hcomplete Q hne hex
    have hfg : f = g := eq_of_subset_of_card_le (hreflect hf hg (hsubQ.trans hQg))
      ((hfacets g hg).1.trans hcard.symm).le
    exact (hQg.trans (hfg ▸ Set.Subset.rfl)).antisymm hsubQ

private theorem signed_singleton_exposed {start r : ℕ} (hstart : 0 < start) (i : Fin r) (c : Bool) :
    ProperExposedLabels (crossPoint start r) (vertexLabels (signedFacets start r))
      {signedLabel start i c} := by
  have hm : signedLabel start i c ∈ vertexLabels (signedFacets start r) := signedLabel_mem_vertices i c
  refine ⟨singleton_subset_iff.mpr hm, ?_, -coordinateSign c • LinearMap.proj i, 1, ?_⟩
  · intro h
    have hnot := signedLabel_mem_vertices (start := start) i (!c)
    rw [← h, Finset.mem_singleton, signedLabel_eq_iff hstart] at hnot
    cases c <;> simp at hnot
  · intro v hv
    obtain ⟨j, b, rfl⟩ := mem_vertices_signedLabel hv
    simp only [LinearMap.smul_apply, LinearMap.proj_apply, crossPoint_apply hstart, smul_eq_mul,
      Finset.mem_singleton, signedLabel_eq_iff hstart, Fin.val_inj]
    by_cases hj : j = i
    · subst j
      cases b <;> cases c <;> norm_num [coordinateSign]
    · simp [hj]


private theorem signed_hull_affineSpan {start r : ℕ} (hstart : 0 < start) (hr : 0 < r) :
    affineSpan ℝ (convexHull ℝ (crossPoint start r '' (vertexLabels (signedFacets start r) : Set ℤ))) =
      ⊤ := by
  let x := crossPoint start r
  let A := x '' (vertexLabels (signedFacets start r) : Set ℤ)
  have hp (i : Fin r) (b : Bool) : x (signedLabel start i b) ∈ A :=
    ⟨_, signedLabel_mem_vertices i b, rfl⟩
  let j : Fin r := ⟨0, hr⟩
  have hmid := (convex_convexHull ℝ A) (subset_convexHull ℝ A (hp j true))
    (subset_convexHull ℝ A (hp j false)) (a := (1/2:ℝ)) (b := (1/2:ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hneg : x (signedLabel start j false) = -x (signedLabel start j true) :=
    crossPoint_antipodal hstart j
  have h0 : (0 : Fin r → ℝ) ∈ convexHull ℝ A := by
    simpa [hneg] using hmid
  have hspan : Submodule.span ℝ A = ⊤ := by
    refine top_unique ?_
    rw [← (Pi.basisFun ℝ (Fin r)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have he : Pi.basisFun ℝ (Fin r) i = x (signedLabel start i true) := by
      funext k
      change Pi.basisFun ℝ (Fin r) i k = crossPoint start r (signedLabel start i true) k
      rw [Pi.basisFun_apply, crossPoint_apply hstart]
      by_cases hik : i = k <;> simp [hik, coordinateSign, Ne.symm]
    rw [he]
    exact Submodule.subset_span (hp i true)
  change affineSpan ℝ (convexHull ℝ A) = ⊤
  rw [affineSpan_convexHull, affineSpan_eq_span_of_zero_mem (convexHull_subset_affineSpan A h0),
    hspan]
  rfl

/-- The initial signed-coordinate convex hull has exactly the specified vertices and boundary
facets. Each specified facet is a simplex. -/
theorem signedFacets_convex_boundary {start r : ℕ} (hstart : 0 < start) (hr : 0 < r) :
    ConvexBoundaryRealization r (signedFacets start r) := by
  let x := crossPoint start r
  let V := vertexLabels (signedFacets start r)
  let P := convexHull ℝ (x '' (V : Set ℤ))
  have hinj := crossPoint_injOn (r := r) hstart
  refine ⟨x, hinj, signed_hull_affineSpan hstart hr, ?_, ?_, ?_⟩
  · refine extremePoints_convexHull_subset.antisymm ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, b, rfl⟩ := mem_vertices_signedLabel hv
    have he := (signed_singleton_exposed hstart i b).hull_face
    have hh : convexHull ℝ (x '' ({signedLabel start i b} : Facet)) = {x (signedLabel start i b)} := by
      simp
    have h' : IsExposed ℝ P {x (signedLabel start i b)} := hh ▸ he.1
    exact h'.isExtreme.mem_extremePoints
  · intro f hf
    obtain ⟨hc, hi, hS⟩ := signedFacets_exposed_data hstart hr hf
    exact ⟨hc, hi, hS.hull_face⟩
  · intro H hproper he
    by_cases hne : H.Nonempty
    · obtain ⟨S, hS, hEq⟩ := proper_exposed_face_of_hull hne hproper he
      obtain ⟨f, hf, hSf⟩ := exposed_subset_sign_choice hstart hS
      exact ⟨f, hf, hEq ▸ convexHull_mono (Set.image_mono hSf)⟩
    · refine ⟨signChoiceFacet start (fun _ : Fin r => true), signChoiceFacet_mem .., ?_⟩
      exact Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.empty_subset _

/-- The initial Lambda member is the simplicial boundary of the standard cross-polytope hull. -/
theorem lambda_initial_cross_convex_boundary (d : ℕ) :
    ConvexBoundaryRealization (d+1) (lambdaFacets d (d+1)) := by
  rw [lambda_initial_cross]
  exact signedFacets_convex_boundary (by decide) (by omega)

#print axioms ConvexBoundaryRealization.maximal_faces
#print axioms lambda_initial_cross_convex_boundary

end KiwiLean.Wave14_4
