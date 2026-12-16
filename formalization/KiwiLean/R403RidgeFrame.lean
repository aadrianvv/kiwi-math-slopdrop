import KiwiLean.R403RidgeReach

/-! # The four parallel ridge bands

The two coordinate directions are the slab height and the ridge height
l on its first tangent space. The transverse space is exactly ker l.
We allow oblique coordinates and use the actual ambient displacements
of the ridges; there is no need to choose an orthonormal basis.
-/

set_option autoImplicit false

open Set
open scoped Classical
noncomputable section
namespace KiwiLean.R403

variable {E T ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Geometry relative to the chosen origin on the first ridge.
The opposite point in the first facet is S.p + S.tangent w.
Central reflection of a displacement z sends it to d-z. -/
structure RidgeFrame (K : Set E) (S : Slab E T ι) (l : T →L[ℝ] ℝ)
    (w : T) (d : E) : Prop where
  closed : S.ClosedDescription K
  inject : Function.Injective S.tangent
  full : ∀ z, S.height z = 0 → ∃ t, S.tangent t = z
  refl : ∀ z, S.p+z ∈ K ↔ S.p+(d-z) ∈ K
  opposite : S.height d = S.width
  low : S.p ∈ K
  high : S.p+S.tangent w ∈ K
  pos : 0 < l w
  bounds : ∀ t, S.p+S.tangent t ∈ K → 0 ≤ l t ∧ l t ≤ l w

namespace RidgeFrame

variable {K : Set E} {S : Slab E T ι} {l : T →L[ℝ] ℝ} {w v t : T} {d z : E}
    (B : RidgeFrame K S l w d)

include B

theorem reach_pos (hv : 0 < l v) :
    S.reaches l K v (S.tangent t) ↔ l t < l w := by
  constructor
  · rintro ⟨a,ha,u,h⟩
    rw [← map_add] at h
    have hh := (B.bounds _ h).2
    rw [map_add,map_add,map_smul,smul_eq_mul,show l u = 0 from u.property,add_zero] at hh
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos ha hv)) hh
  intro ht
  let a := (l w-l t)/l v
  let u : l.ker := ⟨w-t-a • v,by
    change l (w-t-a • v) = 0
    rw [map_sub,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv.ne',sub_self]⟩
  refine ⟨a,div_pos (sub_pos.mpr ht) hv,u,?_⟩
  rw [← map_add, show t+(a • v + (u:T)) = w by dsimp only [u]; abel]
  exact B.high

theorem reach_neg (hv : l v < 0) :
    S.reaches l K v (S.tangent t) ↔ 0 < l t := by
  constructor
  · rintro ⟨a,ha,u,h⟩
    rw [← map_add] at h
    have hh := (B.bounds _ h).1
    rw [map_add,map_add,map_smul,smul_eq_mul,show l u = 0 from u.property,add_zero] at hh
    exact lt_of_le_of_lt hh (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ha hv))
  intro ht
  let a := -(l t)/l v
  let u : l.ker := ⟨-t-a • v,by
    change l (-t-a • v) = 0
    rw [map_sub,map_neg,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv.ne,sub_self]⟩
  refine ⟨a,div_pos_of_neg_of_neg (neg_neg_of_pos ht) hv,u,?_⟩
  rw [← map_add, show t+(a • v + (u:T)) = 0 by dsimp only [u]; abel, map_zero,add_zero]
  exact B.low

private theorem parallel_iff {a : T} :
    (∃ u : l.ker, S.tangent a + S.tangent u = S.tangent t) ↔ l t = l a := by
  constructor
  · rintro ⟨u,h⟩
    rw [← map_add] at h
    rw [← B.inject h,map_add,show l u = 0 from u.property,add_zero]
  intro ht
  exact ⟨⟨t-a,by change l (t-a) = 0; rw [map_sub,ht,sub_self]⟩,
    by change S.tangent a + S.tangent (t-a) = S.tangent t; rw [← map_add,add_sub_cancel]⟩

theorem lower_differences (hv : 0 < l v) (z : E) :
    (z ∈ S.activeBorder l K v 0 \ S.activeBorder l K (-v) 0 ↔
      z ∈ S.parallelBand l K 0) ∧
    (z ∈ S.activeBorder l K (-v) 0 \ S.activeBorder l K v 0 ↔
      z ∈ S.parallelBand l K (S.tangent w)) := by
  by_cases he : S.height z = 0
  · obtain ⟨t,rfl⟩ := B.full _ he
    have hlo := B.parallel_iff (a := 0) (t := t)
    rw [map_zero,map_zero] at hlo
    have hn : l (-v) < 0 := by rwa [map_neg,neg_neg_iff_pos]
    by_cases hk : S.p+S.tangent t ∈ K
    · obtain ⟨h₁,h₂⟩ := B.bounds t hk
      have hp := B.pos
      simp only [mem_sdiff,Slab.activeBorder,Slab.parallelBand,mem_ofPred_eq,he,hk,
        true_and,hlo,B.parallel_iff,B.reach_pos hv,B.reach_neg hn]
      grind
    · simp [Slab.activeBorder,Slab.parallelBand,hk]
  have h₀ : z ∉ S.parallelBand l K 0 := by
    rintro ⟨_,u,rfl⟩
    exact he (by rw [zero_add,S.parallel])
  have h₁ : z ∉ S.parallelBand l K (S.tangent w) := by
    rintro ⟨_,u,rfl⟩
    exact he (by rw [map_add,S.parallel,S.parallel,add_zero])
  simp [Slab.activeBorder,he,h₀,h₁]

theorem flip_active (v : T) (z : E) :
    z ∈ S.activeBorder l K v S.width ↔ d-z ∈ S.activeBorder l K (-v) 0 := by
  have he : S.height (d-z) = 0 ↔ S.height z = S.width := by
    rw [map_sub,B.opposite,sub_eq_zero,eq_comm]
  change _ ∧ _ ∧ S.reaches l K v z ↔ S.height (d-z) = 0 ∧ _ ∧ S.reaches l K (-v) (d-z)
  rw [he,← B.refl z]
  simp only [and_congr_right_iff]
  intro _ _
  constructor
  · rintro ⟨a,ha,u,h⟩
    refine ⟨a,ha,-u,?_⟩
    rw [Submodule.coe_neg,smul_neg,← neg_add,map_neg,
      show d-z + -S.tangent (a • v + (u:T)) = d-(z+S.tangent (a • v+u)) by abel]
    exact (B.refl _).mp h
  · rintro ⟨a,ha,u,h⟩
    refine ⟨a,ha,-u,?_⟩
    apply (B.refl _).mpr
    rw [Submodule.coe_neg]
    convert h using 2
    rw [smul_neg, map_add,map_add,map_neg,map_neg]
    abel

theorem flip_band (a z : E) :
    z ∈ S.parallelBand l K (d-a) ↔ d-z ∈ S.parallelBand l K a := by
  change _ ∧ _ ↔ S.p+(d-z) ∈ K ∧ _
  rw [← B.refl z]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨-u,by rw [Submodule.coe_neg,map_neg]; abel⟩
  · rintro ⟨u,h⟩
    refine ⟨-u,?_⟩
    rw [Submodule.coe_neg,map_neg,show d-a + -S.tangent (u:T) = d-(a+S.tangent u) by abel,
      h,sub_sub_cancel]

theorem upper_differences (hv : 0 < l v) (z : E) :
    (z ∈ S.activeBorder l K v S.width \ S.activeBorder l K (-v) S.width ↔
      z ∈ S.parallelBand l K (d-S.tangent w)) ∧
    (z ∈ S.activeBorder l K (-v) S.width \ S.activeBorder l K v S.width ↔
      z ∈ S.parallelBand l K d) := by
  have h₀ := B.flip_band 0 z
  rw [sub_zero] at h₀
  simp only [mem_sdiff,B.flip_active,neg_neg,B.flip_band,h₀]
  exact (B.lower_differences hv (d-z)).symm

end RidgeFrame
end KiwiLean.R403
