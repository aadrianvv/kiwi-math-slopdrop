import KiwiLean.R403Geometry
import KiwiLean.R403Halfspaces
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# R403 §6: directions of the first-order sweep

Keep the supporting inequalities which can be violated by a point of
(1−t)K+t(−K). Normalize their defining functionals so that the minimum
plus the maximum on K is −1. Both endpoints of the supporting slab
then move by exactly t, and distinct normalized directions have distinct
kernels. No selection of facets or simplicity assumption is needed.
-/

set_option autoImplicit false

open Set Module
open scoped Pointwise

noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- Minkowski interpolation with the reflection through the origin. -/
def reflectionSweep (K : Set E) (t : ℝ) : Set E := (1-t) • K + t • (-K)

theorem mem_reflectionSweep {x : E} {t : ℝ} (hx : x ∈ reflectionSweep K t) :
    ∃ y ∈ K, ∃ z ∈ K, x = (1-t) • y - t • z := by
  obtain ⟨_,hy,_,hz,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨y,hyK,rfl⟩ := Set.mem_smul_set.mp hy
  obtain ⟨z,hzK,rfl⟩ := Set.mem_smul_set.mp hz
  exact ⟨y,hyK,-z,mem_neg.mp hzK,by rw [smul_neg,sub_neg_eq_add]⟩

structure SweepDirection (K : Set E) where
  f : E →L[ℝ] ℝ
  p : E
  q : E
  low : p ∈ K
  high : q ∈ K
  min : ∀ x ∈ K, f p ≤ f x
  max : ∀ x ∈ K, f x ≤ f q
  scale : f p + f q = -1
  width : f p < f q

namespace SweepDirection

variable (D : SweepDirection K)

theorem ne_zero : D.f ≠ 0 := by
  intro h
  have he := D.width
  rw [h] at he
  exact lt_irrefl _ he

/-- In a normalized direction both endpoints translate by the same increment. -/
theorem bounds {x : E} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ reflectionSweep K t) :
    D.f D.p + t ≤ D.f x ∧ D.f x ≤ D.f D.q + t := by
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_reflectionSweep hx
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have h := congrArg (fun a : ℝ => t * a) D.scale
  change t * (D.f D.p + D.f D.q) = t * (-1) at h
  constructor
  · linarith [mul_le_mul_of_nonneg_left (D.min y hy) (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (D.max z hz) ht.1]
  · linarith [mul_le_mul_of_nonneg_left (D.max y hy) (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (D.min z hz) ht.1]

def axis : E := (D.f D.q - D.f D.p)⁻¹ • (D.q - D.p)

theorem axis_value : D.f D.axis = 1 := by
  rw [axis,map_smul,map_sub,smul_eq_mul,inv_mul_cancel₀ (sub_pos.mpr D.width).ne']

/-- Two proportional normals in this normalization must agree, even
before choosing which of their supporting points to use. -/
theorem eq_of_proportional (B : SweepDirection K) {a : ℝ}
    (h : ∀ z, B.f z = a * D.f z) : B.f = D.f := by
  have he : B.f B.p + B.f B.q = a * (D.f D.p + D.f D.q) := by
    rw [h,h,mul_add]
    rcases le_total 0 a with ha|ha
    · have h₁ := B.min D.p D.low
      have h₂ := B.max D.q D.high
      rw [h,h] at h₁ h₂
      linarith [mul_le_mul_of_nonneg_left (D.min B.p B.low) ha,
        mul_le_mul_of_nonneg_left (D.max B.q B.high) ha]
    · have h₁ := B.min D.q D.high
      have h₂ := B.max D.p D.low
      rw [h,h] at h₁ h₂
      linarith [mul_le_mul_of_nonpos_left (D.max B.p B.low) ha,
        mul_le_mul_of_nonpos_left (D.min B.q B.high) ha]
  rw [D.scale,B.scale] at he
  have ha : a = 1 := by linarith
  exact ContinuousLinearMap.ext fun z => by rw [h,ha,one_mul]

/-- A distinct direction is nonconstant when restricted to the tangent plane. -/
theorem transverse (B : SweepDirection K) (hn : B.f ≠ D.f) :
    ∃ v : D.f.ker, B.f (v : E) ≠ 0 := by
  by_contra! h
  apply hn
  apply D.eq_of_proportional B (a := B.f D.axis)
  intro z
  have hv : z - D.f z • D.axis ∈ D.f.ker := by
    change D.f (z - D.f z • D.axis) = 0
    rw [map_sub,map_smul,D.axis_value,smul_eq_mul,mul_one,sub_self]
  have hz : B.f (z - D.f z • D.axis) = 0 := h ⟨_,hv⟩
  rw [map_sub,map_smul,smul_eq_mul] at hz
  linarith

end SweepDirection

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem direction_width (hi : (interior K).Nonempty) {g : E →L[ℝ] ℝ}
    {p q : E} (hp : p ∈ K) (hmin : ∀ z ∈ K, g p ≤ g z)
    (hmax : ∀ z ∈ K, g z ≤ g q) (hs : g p + g q < 0) : g p < g q := by
  refine (hmax p hp).lt_of_ne ?_
  intro he
  have ht : affineSpan ℝ K = ⊤ := top_unique
    ((isOpen_interior.affineSpan_eq_top hi).symm.le.trans (affineSpan_mono ℝ interior_subset))
  have hg : g.toLinearMap.toAffineMap = AffineMap.const ℝ E (g p) := by
    apply AffineMap.ext_on ht
    exact fun z hz => (hmax z hz).trans_eq he.symm |>.antisymm (hmin z hz)
  have he0 : g 0 = g p := congrArg (fun u : E →ᵃ[ℝ] ℝ => u 0) hg
  rw [map_zero] at he0
  linarith

/-- Finite normalized covering of the gained part for every t in [0,1]. -/
theorem sweep_directions (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) :
    ∃ (A : Set (E →L[ℝ] ℝ)), A.Finite ∧ ∃ D : A → SweepDirection K,
      (∀ i, (D i).f = i.val) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ reflectionSweep K t, x ∉ K →
        ∃ i, (D i).f (D i).q < (D i).f x := by
  classical
  obtain ⟨V,hV,hull⟩ := hV
  obtain ⟨c,hc⟩ := hi
  obtain ⟨G,hG,hdesc⟩ := finite_halfspaces hV hull hc
  have hne : K.Nonempty := ⟨c,interior_subset hc⟩
  have hm (g : E →L[ℝ] ℝ) := hK.exists_isMinOn hne g.continuous.continuousOn
  have hM (g : E →L[ℝ] ℝ) := hK.exists_isMaxOn hne g.continuous.continuousOn
  choose p hp hmin using hm
  choose q hq hmax using hM
  let r (g : E →L[ℝ] ℝ) := -(g (p g) + g (q g))
  let A := (fun g : E →L[ℝ] ℝ => (r g)⁻¹ • g) '' {g | g ∈ G ∧ 0 < r g}
  have ha : A.Finite := (hG.subset (fun _ h => h.1)).image _
  have hex (i : A) : ∃ D : SweepDirection K, D.f = i.val := by
    obtain ⟨g,⟨_,hg⟩,e⟩ := i.property
    have hl (z) (hz : z ∈ K) : g (p g) ≤ g z := hmin g hz
    have hu (z) (hz : z ∈ K) : g z ≤ g (q g) := hmax g hz
    have hlt := direction_width ⟨c,hc⟩ (hp g) hl hu (neg_pos.mp hg)
    refine ⟨⟨(r g)⁻¹ • g,p g,q g,hp g,hq g,
      fun z hz => mul_le_mul_of_nonneg_left (hl z hz) (inv_pos.mpr hg).le,
      fun z hz => mul_le_mul_of_nonneg_left (hu z hz) (inv_pos.mpr hg).le,?_,
      mul_lt_mul_of_pos_left hlt (inv_pos.mpr hg)⟩,e⟩
    change (r g)⁻¹ * g (p g) + (r g)⁻¹ * g (q g) = -1
    rw [← mul_add,show g (p g) + g (q g) = -r g by simp [r],
      mul_neg,inv_mul_cancel₀ hg.ne']
  choose D hD using hex
  refine ⟨A,ha,D,hD,?_⟩
  intro t ht x hx hx'
  rw [hdesc] at hx'
  push Not at hx'
  obtain ⟨g,hg,hbad⟩ := hx'
  have hq' := (hdesc _).mp (hq g) g hg
  rw [map_sub] at hq' hbad
  have hlt : g (q g) < g x := by linarith
  have hr : 0 < r g := by
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_reflectionSweep hx
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hlt
    have hL : g (p g) ≤ g z := hmin g hz
    have hU : g y ≤ g (q g) := hmax g hy
    by_contra! h
    unfold r at h
    linarith [mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hL ht.1,mul_nonpos_of_nonneg_of_nonpos ht.1 h]
  let i : A := ⟨_,⟨g,⟨hg,hr⟩,rfl⟩⟩
  refine ⟨i,?_⟩
  rw [hD]
  have hm : g (D i).q ≤ g (q g) := hmax g (D i).high
  exact mul_lt_mul_of_pos_left (hm.trans_lt hlt) (inv_pos.mpr hr)

end KiwiLean.R403
