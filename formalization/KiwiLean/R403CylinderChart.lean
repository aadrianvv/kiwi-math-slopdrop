import KiwiLean.R403PlanarSufficiency
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-! # A fundamental cylinder for one zonotope generator

The quotient of a zonotope by a generator is a zonotope. Its product
with a unit interval is a bounded fundamental cell for the discrete
translations in that generator, meeting the same orbits as the body.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Module
open scoped ENNReal lp Classical Topology Pointwise Real

noncomputable section
namespace KiwiLean.R403.Riesz


variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {v : E} {A Ω : Set E}

theorem generator_chart [FiniteDimensional ℝ E] (hv : v ≠ 0) :
    ∃ (l : E →L[ℝ] ℝ) (e : E ≃L[ℝ] (l.ker × ℝ)), e v = (0,1) := by
  let g := InnerProductSpace.toDual ℝ E v
  have hg : 0 < g v := by
    change 0 < inner ℝ v v
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  let l := (g v)⁻¹ • g
  have hl : l v = 1 := inv_mul_cancel₀ hg.ne'
  let p := (ContinuousLinearMap.id ℝ E - l.smulRight v).codRestrict l.ker (by
    intro x
    change l (x - l x • v) = 0
    rw [map_sub, map_smul, hl, smul_eq_mul, mul_one, sub_self])
  let e := p.prod l
  let s := fun z : l.ker × ℝ => (z.1:E) + z.2 • v
  have left : Function.LeftInverse s e := fun x => sub_add_cancel _ _
  have right : Function.RightInverse s e := by
    rintro ⟨x,r⟩
    have h : l ((x:E) + r • v) = r := by
      rw [map_add, map_smul, hl, smul_eq_mul, mul_one, show l x = 0 from x.2, zero_add]
    refine Prod.ext (Subtype.ext ?_) h
    change (x:E) + r • v - l ((x:E) + r • v) • v = x
    rw [h, add_sub_cancel_right]
  refine ⟨l, (LinearEquiv.ofBijective e.toLinearMap
    ⟨left.injective, right.surjective⟩).toContinuousLinearEquiv, Prod.ext (Subtype.ext ?_) hl⟩
  change v - l v • v = 0
  rw [hl, one_smul, sub_self]

private theorem map_segment (P : E →L[ℝ] D) (x y : E) :
    P '' segment ℝ x y = segment ℝ (P x) (P y) :=
  image_segment ℝ P.toLinearMap.toAffineMap x y

theorem zonotope_image (P : E →L[ℝ] D) (h : IsZonotope A) : IsZonotope (P '' A) := by
  obtain ⟨n,p,q,rfl⟩ := h
  refine ⟨n, fun i => P (p i), fun i => P (q i), ?_⟩
  rw [image_finsetSum]
  simp_rw [map_segment]

theorem translated_segments_zonotope (n : ℕ) (p q : Fin n → E) (c : E) :
    IsZonotope ({c} + ∑ i, segment ℝ (p i) (q i)) := by
  refine ⟨n+1, Fin.cons c p, Fin.cons c q, ?_⟩
  simp [Fin.sum_univ_succ]

variable (e : E ≃L[ℝ] (D × ℝ))

def baseProjection : E →L[ℝ] D :=
  (ContinuousLinearMap.fst ℝ D ℝ).comp e.toContinuousLinearMap

def baseSet (A : Set E) : Set D := baseProjection e '' A

def cylinder (A : Set E) : Set E :=
  e ⁻¹' (baseSet e A ×ˢ Ioc (0:ℝ) 1)

theorem base_projection_eq (hv : e v = (0,1)) (h : Ω = A + segment ℝ (0:E) v) :
    baseSet e Ω = baseSet e A := by
  have h₀ : baseProjection e v = 0 := congrArg Prod.fst hv
  unfold baseSet
  rw [h, image_add, map_segment, map_zero, h₀, segment_same, singleton_zero, add_zero]

theorem base_open (hv : e v = (0,1)) (h : Ω = A + segment ℝ (0:E) v)
    (hi : (interior Ω).Nonempty) : (interior (baseSet e A)).Nonempty := by
  rw [← base_projection_eq e hv h]
  have ho : IsOpenMap (baseProjection e) := isOpenMap_fst.comp e.isOpenMap
  exact (hi.image _).mono (ho.image_interior_subset _)

theorem base_compact (ha : IsCompact A) : IsCompact (baseSet e A) :=
  ha.image (baseProjection e).continuous

theorem cylinder_bound (ha : IsCompact A) :
    ∃ C : Set E, IsCompact C ∧ cylinder e A ⊆ C := by
  refine ⟨e.symm '' (baseSet e A ×ˢ Icc (0:ℝ) 1),
    ((base_compact e ha).prod isCompact_Icc).image e.symm.continuous, ?_⟩
  intro x hx
  exact ⟨e x, ⟨hx.1,Ioc_subset_Icc_self hx.2⟩, e.symm_apply_apply _⟩

theorem cylinder_unique (hv : e v = (0,1)) (x : E) (hx : x ∈ cylinder e A)
    (n : ℤ) (hn : x+n • v ∈ cylinder e A) : n = 0 := by
  have h : (e (x+n • v)).2 ∈ Ioc (0:ℝ) 1 := hn.2
  rw [map_add, map_zsmul, hv] at h
  change (e x).2 + n • (1:ℝ) ∈ Ioc (0:ℝ) 1 at h
  exact (existsUnique_add_zsmul_mem_Ioc (show (0:ℝ) < 1 from zero_lt_one)
    (e x).2 0).unique (by simpa using h) (by simpa using hx.2)

theorem to_cylinder (hv : e v = (0,1)) (h : Ω = A + segment ℝ (0:E) v)
    (x : E) (hx : x ∈ Ω) : ∃ n : ℤ, x+n • v ∈ cylinder e A := by
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc
    (show (0:ℝ) < 1 from zero_lt_one) (e x).2 0
  have h₀ : (e x).1 ∈ baseSet e A := by
    rw [← base_projection_eq e hv h]
    exact mem_image_of_mem (baseProjection e) hx
  refine ⟨n, ?_⟩
  change e (x+n • v) ∈ baseSet e A ×ˢ Ioc (0:ℝ) 1
  rw [map_add, map_zsmul, hv]
  exact ⟨by simpa using h₀, by simpa using hn⟩

theorem from_cylinder (hv : e v = (0,1)) (h : Ω = A + segment ℝ (0:E) v)
    (x : E) (hx : x ∈ cylinder e A) : ∃ n : ℤ, x+n • v ∈ Ω := by
  obtain ⟨y, hy, he⟩ := hx.1
  change (e y).1 = (e x).1 at he
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc
    (show (0:ℝ) < 1 from zero_lt_one) ((e x).2 - (e y).2) 0
  let r := (e x).2 - (e y).2 + n • (1:ℝ)
  have hr : r ∈ Icc (0:ℝ) 1 := by simpa [r] using Ioc_subset_Icc_self hn
  refine ⟨n, ?_⟩
  rw [h]
  refine ⟨y, hy, r • v, ?_, ?_⟩
  · rw [segment_eq_image]
    exact ⟨r, hr, by simp⟩
  · apply e.injective
    rw [map_add, map_smul, map_add, map_zsmul, hv]
    apply Prod.ext
    · simp [he]
    · change (e y).2 + r * (1:ℝ) = (e x).2 + n • (1:ℝ)
      rw [mul_one]
      unfold r
      abel

end KiwiLean.R403.Riesz
