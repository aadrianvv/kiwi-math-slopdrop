import KiwiLean.S0004.ChainGeometry
import Mathlib.Analysis.Convex.Body
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Realize the actual polygonal chains as compact convex Euclidean bodies,
with the correct Lebesgue volume, Minkowski addition, and positive dilations.
This is the input type used by the ordinary Alexandrov–Fenchel inequality. -/
namespace KiwiLean.S0004
open Set MeasureTheory
open scoped BigOperators Pointwise

variable {ι : Type*} [Fintype ι]

lemma neighbor_smul (A : ι → ι → ℝ) (c : ℝ) (y : ι → ℝ) (i : ι) :
    neighbor A (c • y) i = c * neighbor A y i := by
  simp only [neighbor,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma chainPoly_isClosed (A : ι → ι → ℝ) (U : ι → ℝ) : IsClosed (ChainPoly A U) := by
  have he : ChainPoly A U = ⋂ i, {z : ι → ℝ | 0 ≤ z i} ∩ {z | z i ≤ U i} ∩
      {z | neighbor A z i ≤ z i} := by
    ext z
    simp only [ChainPoly,mem_ofPred_eq,mem_iInter,mem_inter_iff,and_assoc]
  rw [he]
  exact isClosed_iInter fun i => ((isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)).inter
    (isClosed_le (continuous_neighbor A i) (continuous_apply i))

lemma chainPoly_isCompact (A : ι → ι → ℝ) (U : ι → ℝ) : IsCompact (ChainPoly A U) :=
  (isCompact_Icc (α := ι → ℝ) (a := 0) (b := U)).of_isClosed_subset (chainPoly_isClosed A U)
    (fun _ hz => ⟨fun i => (hz i).1,fun i => (hz i).2.1⟩)

lemma chainPoly_convex (A : ι → ι → ℝ) (U : ι → ℝ) : Convex ℝ (ChainPoly A U) := by
  intro y hy z hz c d hc hd hcd i
  have hlin : neighbor A (c • y + d • z) i = c*neighbor A y i + d*neighbor A z i := by
    rw [neighbor_add,neighbor_smul,neighbor_smul]
  refine ⟨add_nonneg (mul_nonneg hc (hy i).1) (mul_nonneg hd (hz i).1),?_,?_⟩
  · change c*y i+d*z i ≤ U i
    calc
      _ ≤ c*U i+d*U i := add_le_add (mul_le_mul_of_nonneg_left (hy i).2.1 hc)
        (mul_le_mul_of_nonneg_left (hz i).2.1 hd)
      _ = _ := by rw [← add_mul,hcd,one_mul]
  · rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy i).2.2 hc) (mul_le_mul_of_nonneg_left (hz i).2.2 hd)

lemma zero_mem_chainPoly (A : ι → ι → ℝ) {U : ι → ℝ} (hU : ∀ i, 0 ≤ U i) :
    (0 : ι → ℝ) ∈ ChainPoly A U := by
  intro i
  refine ⟨le_rfl,hU i,?_⟩
  simp [neighbor]

lemma smul_mem_chainPoly (A : ι → ι → ℝ) {c : ℝ} (hc : 0 ≤ c) {U y : ι → ℝ}
    (hy : y ∈ ChainPoly A U) : c • y ∈ ChainPoly A (c • U) := by
  intro i
  refine ⟨mul_nonneg hc (hy i).1,mul_le_mul_of_nonneg_left (hy i).2.1 hc,?_⟩
  rw [neighbor_smul]
  exact mul_le_mul_of_nonneg_left (hy i).2.2 hc

lemma chainPoly_smul_pos (A : ι → ι → ℝ) {c : ℝ} (hc : 0 < c) (U : ι → ℝ) :
    ChainPoly A (c • U) = c • ChainPoly A U := by
  ext y
  constructor
  · intro hy
    have H := smul_mem_chainPoly A (inv_nonneg.mpr hc.le) hy
    rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at H
    exact ⟨c⁻¹ • y,H,by change c • (c⁻¹ • y) = y; rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]⟩
  · rintro ⟨z,hz,rfl⟩
    exact smul_mem_chainPoly A hc.le hz

variable {m : ℕ}

/-- The true chain body in Euclidean space, with the product-coordinate set
transported by the canonical volume-preserving isomorphism. -/
noncomputable def polygonalBody (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU : ∀ i, 0 ≤ U i) : ConvexBody (EuclideanSpace ℝ (Fin m)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  refine ⟨e '' PolygonalPoly x U,?_,?_,?_⟩
  · rw [polygonalPoly_eq hx]
    exact (chainPoly_convex _ _).linear_image e.toLinearMap
  · rw [polygonalPoly_eq hx]
    exact (chainPoly_isCompact _ _).image e.toLinearMap.continuous_of_finiteDimensional
  · rw [polygonalPoly_eq hx]
    exact ⟨e 0,0,zero_mem_chainPoly _ hU,rfl⟩

theorem volume_polygonalBody (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU : ∀ i, 0 ≤ U i) : volume (↑(polygonalBody x hx U hU) : Set (EuclideanSpace ℝ (Fin m))) = volume (PolygonalPoly x U) := by
  let e := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin m)
  change volume (e '' PolygonalPoly x U) = _
  rw [e.image_eq_preimage_symm,he.symm.measure_preimage_equiv]

theorem polygonalBody_add (x : ℕ → ℝ) (hx : StrictMono x) (U V : Fin m → ℝ)
    (hU₀ : ∀ i, 0 ≤ U i) (hV₀ : ∀ i, 0 ≤ V i) (hU : ConcaveChain x U) (hV : ConcaveChain x V) :
    polygonalBody x hx (U+V) (fun i => add_nonneg (hU₀ i) (hV₀ i)) =
      polygonalBody x hx U hU₀ + polygonalBody x hx V hV₀ := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_add]
  change (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm '' PolygonalPoly x (U+V) = _
  rw [polygonalPoly_add hx hU₀ hV₀ hU hV]
  exact Set.image_add _

theorem polygonalBody_smul_pos (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0 ≤ U i) {c : ℝ} (hc : 0<c) :
    polygonalBody x hx (c • U) (fun i => mul_nonneg hc.le (hU₀ i)) = c • polygonalBody x hx U hU₀ := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_smul]
  let e := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  change e '' PolygonalPoly x (c • U) = c • (e '' PolygonalPoly x U)
  rw [polygonalPoly_eq hx,polygonalPoly_eq hx,chainPoly_smul_pos _ hc]
  exact image_smul_set e c _

#print axioms volume_polygonalBody
#print axioms polygonalBody_add
#print axioms polygonalBody_smul_pos

end KiwiLean.S0004
