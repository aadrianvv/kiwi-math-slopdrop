module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace KiwiLean.P1a

theorem on_plane_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V →ₗ[ℝ] ℝ) (c : ℝ) (A : Finset V)
    (hA : ∀ a ∈ A, c ≤ φ a) {x : V} (hx : x ∈ convexHull ℝ (A : Set V))
    (hφ : φ x = c) :
    x ∈ convexHull ℝ ((A.filter (fun a => φ a = c) : Finset V) : Set V) := by
  classical
  obtain ⟨w,hw,hOne,hX⟩ := Finset.mem_convexHull'.mp hx
  have Hφ : ∑ a ∈ A, w a*φ a = c := by
    have H := congrArg φ hX
    simpa only [map_sum,map_smul,smul_eq_mul,hφ] using H
  have Hzero : ∑ a ∈ A, w a*(φ a-c) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,Hφ,← Finset.sum_mul,hOne,one_mul,sub_self]
  have HzeroEach := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a ha => mul_nonneg (hw a ha) (sub_nonneg.mpr (hA a ha)))).mp Hzero
  have Houtside (a : V) (ha : a ∈ A) (hn : a ∉ A.filter (fun a => φ a=c)) :
      w a = 0 := by
    have hne : φ a ≠ c := fun he => hn (Finset.mem_filter.mpr ⟨ha,he⟩)
    exact (mul_eq_zero.mp (HzeroEach a ha)).resolve_right (sub_ne_zero.mpr hne)
  apply Finset.mem_convexHull'.mpr
  refine ⟨w,(fun a ha => hw a (Finset.mem_filter.mp ha).1),?_,?_⟩
  · rw [Finset.sum_subset (Finset.filter_subset _ _) Houtside]
    exact hOne
  · rw [Finset.sum_subset (Finset.filter_subset _ _) (fun a ha ht => by rw [Houtside a ha ht,zero_smul])]
    exact hX

/-- If the points on the limiting separating plane are affinely
independent, weak separation of the two assigned vertex sets suffices
for disjoint closed hulls. -/
theorem weakly_separated_hulls_disjoint {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (A B : Finset V) (φ : V →ₗ[ℝ] ℝ) (c : ℝ)
    (hA : ∀ a ∈ A, c ≤ φ a) (hB : ∀ b ∈ B, φ b ≤ c)
    (hAB : Disjoint A B)
    (hInd : AffineIndependent ℝ
      ((↑) : {v // v ∈ (A ∪ B).filter (fun a => φ a = c)} → V)) :
    Disjoint (convexHull ℝ (A : Set V)) (convexHull ℝ (B : Set V)) := by
  classical
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  have hxlo : c ≤ φ x := convexHull_min hA (convex_halfSpace_ge φ.isLinear c) hxa
  have hxhi : φ x ≤ c := convexHull_min hB (convex_halfSpace_le φ.isLinear c) hxb
  have Eq : φ x = c := hxhi.antisymm hxlo
  have HA := on_plane_convexHull φ c A hA hxa Eq
  have HB₀ := on_plane_convexHull (-φ) (-c) B
    (fun b hb => by simpa using neg_le_neg (hB b hb)) hxb (by simpa using congrArg Neg.neg Eq)
  have HB : x ∈ convexHull ℝ ((B.filter (fun a => φ a=c) : Finset V) : Set V) := by
    simpa only [LinearMap.neg_apply,neg_inj] using HB₀
  let S := (A∪B).filter (fun a => φ a=c)
  let A' := A.filter (fun a => φ a=c)
  let B' := B.filter (fun a => φ a=c)
  have HA' : A' ⊆ S := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inl h₁),h₂⟩
  have HB' : B' ⊆ S := by
    intro b hb
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inr h₁),h₂⟩
  have H := hInd.convexHull_inter HA' HB'
  have HE : A' ∩ B' = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have HH : x ∈ convexHull ℝ ((A' ∩ B' : Finset V) : Set V) := by
    rw [Finset.coe_inter,H]
    exact ⟨HA,HB⟩
  simp [HE] at HH

#print axioms weakly_separated_hulls_disjoint
end KiwiLean.P1a
