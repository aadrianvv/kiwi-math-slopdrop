import KiwiLean.R191.FacetIncidence
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card

/-!
# R191 §5: counting actual exposed faces of a convex hull

The geometric statistic below counts nonempty exposed subsets of a specified
affine dimension, using Mathlib's IsExposed. For general-position samples
spanning the ambient space this agrees with the finite sample-support count.
The inverse map takes a face to its tight sample points.
-/

set_option autoImplicit false

open Finset Module
open scoped Classical

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every convex combination on a supported hyperplane already belongs to
the hull of the tight points. Prove this by checking convexity of the set
obeying this implication, not by choosing barycentric coefficients. -/
theorem ExposesOn.hull_bound {S A : Finset E} {u : E →ᵃ[ℝ] ℝ}
    (hu : ExposesOn S A u) {x : E} (hx : x ∈ convexHull ℝ (↑S : Set E)) :
    u x ≤ 0 ∧ (u x = 0 → x ∈ convexHull ℝ (↑A : Set E)) := by
  let T := {z | u z ≤ 0 ∧ (u z = 0 → z ∈ convexHull ℝ (↑A : Set E))}
  have hsub : (↑S : Set E) ⊆ T := fun z hz =>
    ⟨hu.1 z hz,fun h => subset_convexHull ℝ _ ((hu.2 z hz).mp h)⟩
  have ht : Convex ℝ T := by
    refine convex_iff_forall_pos.mpr ?_
    rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩ a b ha hb hab
    have hu' : u (a • y + b • z) = a * u y + b * u z := Convex.combo_affine_apply hab
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ha.le hy
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hb.le hz
    refine ⟨hu'.trans_le (add_nonpos h₁ h₂),?_⟩
    intro he
    have e₁ : u y = 0 := hy.eq_or_lt.resolve_right fun h =>
      (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha h) h₂).ne (hu'.symm.trans he)
    have e₂ : u z = 0 := hz.eq_or_lt.resolve_right fun h =>
      (add_neg_of_nonpos_of_neg h₁ (mul_neg_of_pos_of_neg hb h)).ne (hu'.symm.trans he)
    exact convex_convexHull ℝ _ (hy' e₁) (hz' e₂) ha.le hb.le hab
  exact convexHull_min hsub ht hx

theorem ExposesOn.tight_hull {S A : Finset E} {u : E →ᵃ[ℝ] ℝ}
    (hu : ExposesOn S A u) (ha : A ⊆ S) :
    convexHull ℝ (↑A : Set E) = {x ∈ convexHull ℝ (↑S : Set E) | u x = 0} := by
  apply Set.Subset.antisymm
  · have hs : (↑A : Set E) ⊆ u ⁻¹' ({0} : Set ℝ) :=
      fun z hz => (hu.2 z (ha hz)).mpr hz
    have hs' := convexHull_min hs ((convex_singleton _).affine_preimage u)
    exact fun _ hx => ⟨convexHull_mono (coe_subset.mpr ha) hx,hs' hx⟩
  · exact fun _ hx => (hu.hull_bound hx.1).2 hx.2

theorem ExposesOn.recover {S A : Finset E} {u : E →ᵃ[ℝ] ℝ}
    (hu : ExposesOn S A u) (ha : A ⊆ S) :
    S.filter (fun z => z ∈ convexHull ℝ (↑A : Set E)) = A := by
  ext z
  rw [mem_filter]
  constructor
  · rintro ⟨hz,h⟩
    rw [hu.tight_hull ha] at h
    exact (hu.2 z hz).mp h.2
  · exact fun h => ⟨ha h,subset_convexHull ℝ _ h⟩

/-- All i-faces, defined intrinsically on the hull. The dimension is the
rank of the direction space of the affine span. -/
def exposedFaces (P : Set E) (i : ℕ) : Set (Set E) :=
  {F | F.Nonempty ∧ IsExposed ℝ P F ∧ finrank ℝ (vectorSpan ℝ F) = i}

theorem exposed_has_support {S : Finset E} {F : Set E}
    (hn : F.Nonempty) (hf : IsExposed ℝ (convexHull ℝ (↑S : Set E)) F) :
    ∃ A ⊆ S, (∃ u, ExposesOn S A u) ∧ convexHull ℝ (↑A : Set E) = F := by
  obtain ⟨l,rfl⟩ := hf hn
  obtain ⟨w, hw, hmax⟩ := hn
  let u := l.toLinearMap.toAffineMap - AffineMap.const ℝ E (l w)
  let A := S.filter fun z => u z = 0
  have ha : A ⊆ S := filter_subset _ _
  have hu : ExposesOn S A u := by
    constructor
    · exact fun z hz => sub_nonpos.mpr (hmax z (subset_convexHull ℝ _ hz))
    · intro z hz
      exact ⟨fun h => mem_filter.mpr ⟨hz,h⟩,fun h => (mem_filter.mp h).2⟩
  refine ⟨A,ha,⟨u,hu⟩,?_⟩
  rw [hu.tight_hull ha]
  ext z
  change (z ∈ convexHull ℝ (↑S : Set E) ∧ l z - l w = 0) ↔ _
  constructor
  · rintro ⟨hz,he⟩
    exact ⟨hz,fun y hy => (hmax y hy).trans_eq (sub_eq_zero.mp he).symm⟩
  · rintro ⟨hz,hz'⟩
    exact ⟨hz, sub_eq_zero.mpr ((hmax z hz).antisymm (hz' w hw))⟩

variable [FiniteDimensional ℝ E]

theorem ExposesOn.isExposed {S A : Finset E} {u : E →ᵃ[ℝ] ℝ}
    (hu : ExposesOn S A u) (ha : A ⊆ S) :
    IsExposed ℝ (convexHull ℝ (↑S : Set E)) (convexHull ℝ (↑A : Set E)) := by
  rw [hu.tight_hull ha]
  intro hn
  obtain ⟨w,hw,he⟩ := hn
  refine ⟨u.linear.toContinuousLinearMap,?_⟩
  have herr (z : E) : u z = u.linear z + u 0 := congrFun u.decomp z
  ext z
  constructor
  · rintro ⟨hz,heq⟩
    refine ⟨hz,fun y hy => ?_⟩
    change u.linear y ≤ u.linear z
    linarith [(hu.hull_bound hy).1,herr y,herr z]
  · rintro ⟨hz,hmax⟩
    have hle : u.linear w ≤ u.linear z := hmax w hw
    refine ⟨hz,(hu.hull_bound hz).1.antisymm ?_⟩
    linarith [herr w,herr z]

omit [FiniteDimensional ℝ E] in
private theorem direction_rank {A : Finset E} (hi : AffineIndependent ℝ (fun y : A => (y : E)))
    (hn : A.Nonempty) :
    finrank ℝ (vectorSpan ℝ (convexHull ℝ (↑A : Set E))) + 1 = A.card := by
  have : Nonempty A := hn.to_subtype
  have h := hi.finrank_vectorSpan_add_one
  have hr : Set.range (fun y : A => (y : E)) = (↑A : Set E) := by
    ext z
    exact ⟨fun ⟨a,ha⟩ => ha ▸ a.property,fun hz => ⟨⟨z,hz⟩,rfl⟩⟩
  rw [hr,Fintype.card_coe] at h
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  exact h

omit [FiniteDimensional ℝ E] in
theorem SampleGeneralPosition.independent_of_subset {S A : Finset E}
    (hg : SampleGeneralPosition S) (hs : finrank ℝ E + 1 ≤ S.card)
    (ha : A ⊆ S) (hsize : A.card ≤ finrank ℝ E + 1) :
    AffineIndependent ℝ (fun z : A => (z : E)) := by
  obtain ⟨B,hAB,hBS,hB⟩ := exists_subsuperset_card_eq ha hsize hs
  exact (hg B hBS hB).mono (coe_subset.mpr hAB)

/-- If the sample spans in general position, a subset whose hull has
dimension strictly below d has exactly one more point than its dimension. -/
theorem SampleGeneralPosition.card_of_rank_lt {S A : Finset E} {i : ℕ}
    (hg : SampleGeneralPosition S) (hs : finrank ℝ E + 1 ≤ S.card)
    (ha : A ⊆ S) (hn : A.Nonempty) (hi : i < finrank ℝ E)
    (hr : finrank ℝ (vectorSpan ℝ (convexHull ℝ (↑A : Set E))) = i) :
    A.card = i+1 := by
  have hsize : A.card ≤ finrank ℝ E := by
    by_contra! h
    obtain ⟨B,hBA,hB⟩ := exists_subset_card_eq h
    have hb : B.Nonempty := card_pos.mp (hB.symm ▸ Nat.succ_pos _)
    have hd := direction_rank (hg B (hBA.trans ha) hB) hb
    have hm := Submodule.finrank_mono (vectorSpan_mono ℝ
      (convexHull_mono (𝕜 := ℝ) (coe_subset.mpr hBA)))
    omega
  rw [← direction_rank (hg.independent_of_subset hs ha (hsize.trans (Nat.le_succ _))) hn,hr]

/-- Every exposed hull face is represented by a sample support of exactly
the expected size, and conversely. -/
theorem exposedFaces_eq_supports {S : Finset E} {i : ℕ}
    (hg : SampleGeneralPosition S) (hs : finrank ℝ E + 1 ≤ S.card) (hi : i < finrank ℝ E) :
    exposedFaces (convexHull ℝ (↑S : Set E)) i =
      (fun A : Finset E => convexHull ℝ (↑A : Set E)) '' (↑(faceSupports S i) : Set (Finset E)) := by
  ext F
  constructor
  · rintro ⟨hn,hf,hr⟩
    obtain ⟨A,ha,hu,rfl⟩ := exposed_has_support hn hf
    have hn' := coe_nonempty.mp (convexHull_nonempty_iff.mp hn)
    exact ⟨A,mem_faceSupports.mpr ⟨⟨ha,hg.card_of_rank_lt hs ha hn' hi hr⟩,hu⟩,rfl⟩
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨⟨ha,hsize⟩,u,hu⟩ := mem_faceSupports.mp hA
    have hn : A.Nonempty := card_pos.mp (by omega)
    have hdim := direction_rank (hg.independent_of_subset hs ha (by omega)) hn
    refine ⟨convexHull_nonempty_iff.mpr (coe_nonempty.mpr hn),hu.isExposed ha,?_⟩
    exact Nat.add_right_cancel (hdim.trans hsize)

/-- Cardinality of the geometric face set, with no unspecified statistic
or counting hypotheses. -/
theorem exposedFaces_ncard {S : Finset E} {i : ℕ}
    (hg : SampleGeneralPosition S) (hs : finrank ℝ E + 1 ≤ S.card) (hi : i < finrank ℝ E) :
    (exposedFaces (convexHull ℝ (↑S : Set E)) i).ncard = (faceSupports S i).card := by
  rw [exposedFaces_eq_supports hg hs hi]
  have hinj : Set.InjOn (fun A : Finset E => convexHull ℝ (↑A : Set E))
      (↑(faceSupports S i) : Set (Finset E)) := by
    intro A hA B hB he
    obtain ⟨⟨ha,_⟩,u,hu⟩ := mem_faceSupports.mp hA
    obtain ⟨⟨hb,_⟩,v,hv⟩ := mem_faceSupports.mp hB
    change convexHull ℝ (↑A : Set E) = convexHull ℝ (↑B : Set E) at he
    exact (hu.recover ha).symm.trans (by rw [he,hv.recover hb])
  rw [hinj.ncard_image, Set.ncard_coe_finset]

/-- R191 §5, one-point charge for actual i-dimensional exposed faces. -/
theorem exposedFaces_change_le {S : Finset E} {x : E} {i : ℕ}
    (hg : SampleGeneralPosition (insert x S)) (hs : finrank ℝ E + 1 ≤ S.card)
    (hi : i < finrank ℝ E) :
    |((exposedFaces (convexHull ℝ (↑(insert x S) : Set E)) i).ncard : ℝ) -
        (exposedFaces (convexHull ℝ (↑S : Set E)) i).ncard| ≤
      2 ^ (finrank ℝ E + 1) * (visibleSupports S x).card := by
  have hg' : SampleGeneralPosition S :=
    fun B hB hsize => hg B (hB.trans (subset_insert _ _)) hsize
  rw [exposedFaces_ncard hg (hs.trans (card_le_card (subset_insert x S))) hi,
    exposedFaces_ncard hg' hs hi]
  exact faceSupports_change_le hg ((Nat.le_succ _).trans hs) hi

end KiwiLean.R191
