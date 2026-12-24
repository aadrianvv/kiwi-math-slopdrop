import KiwiLean.P9a.TraceSites
import KiwiLean.P9a.WidthLevels

/-! A thickened convex body in maximum-frame coordinates. The entire trace
is still the original trace, even if its genuine hull has empty interior. -/
namespace KiwiLean.P9a.Geometry
open Set Module Wave2_6 Metric
noncomputable section

variable {d : ℕ}


private theorem norm_of_frame (hd : 0 < d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, |x i| ≤ 1) : ‖x‖ ≤ d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = (d : ℝ) := by simp
    _ ≤ _ := by nlinarith

def coreRadius (d : ℕ) := 1 / (2*(d:ℝ))
def capRadius (d : ℕ) := 1 / (8*(d:ℝ)^2)

structure Frame (P : Poly d) where
  o : ZVec d
  ho : o ∈ P.pts
  g : RVec d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)
  K : Set (EuclideanSpace ℝ (Fin d))
  q : EuclideanSpace ℝ (Fin d)
  compact : IsCompact K
  convex : Convex ℝ K
  subset : body g o P ⊆ K
  small : K ⊆ closedBall 0 d
  inner : closedBall q (coreRadius d) ⊆ K
  trace : ∀ x ∈ K, x ∈ transported g → x ∈ site g o '' (P.pts : Set _)
  dual : ∃ B, ShortDual (transported g) B

private theorem core_coords (q x : EuclideanSpace ℝ (Fin d))
    (hq : ∀ i, q i = coreRadius d) (hx : x ∈ closedBall q (coreRadius d))
    (i : Fin d) : x i ∈ Icc 0 (1/(d:ℝ)) := by
  rw [mem_closedBall, dist_eq_norm] at hx
  have hh := (PiLp.norm_apply_le (x-q) i).trans hx
  rw [Real.norm_eq_abs] at hh
  change |x i - q i| ≤ coreRadius d at hh
  rw [hq, coreRadius] at hh
  have he : 1/(d:ℝ) = 2 * (1/(2*(d:ℝ))) := by ring
  rw [he]
  exact ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩

set_option maxHeartbeats 600000 in
theorem frame_exists (hd : 0 < d) (P : Poly d) (hne : P.pts.Nonempty) :
    Nonempty (Frame P) := by
  obtain ⟨o, ho⟩ := hne
  obtain ⟨r, hr, hs⟩ := lattice_buffer P
  let K := (fun x ↦ x + standardLattice o) ⁻¹' cthickening r P.hull
  have hc : Convex ℝ K := (P.convex.cthickening r).translate_preimage_left _
  let F := (fun z ↦ standardLattice (z-o)) '' (P.pts : Set _) ∪
    range (fun i ↦ r • Pi.basisFun ℝ (Fin d) i)
  have hf : F.Finite := (P.pts.finite_toSet.image _).union (finite_range _)
  have hk : F ⊆ K := by
    rintro x (⟨z, hz, rfl⟩ | ⟨i, rfl⟩)
    · change standardLattice (z-o) + standardLattice o ∈ cthickening r P.hull
      rw [← std_add, sub_add_cancel]
      exact self_subset_cthickening (δ := r) P.hull ((P.mem_hull z).mpr hz)
    change r • Pi.basisFun ℝ (Fin d) i + standardLattice o ∈ cthickening r P.hull
    apply mem_cthickening_of_dist_le _ _ _ _ ((P.mem_hull o).mpr ho)
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      Pi.basisFun_apply, Pi.norm_single, norm_one, mul_one]
  obtain ⟨b, hb, hbox⟩ := maximal_frame hf hr (fun i ↦ Or.inr (mem_range_self i))
  let g : RVec d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm
  let q : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ coreRadius d
  let T := convexHull ℝ F
  have ht : T ⊆ K := convexHull_min hk hc
  have hct := convex_convexHull ℝ F
  have hst (z : ZVec d) (hz : z ∈ P.pts) : standardLattice (z-o) ∈ T :=
    subset_convexHull ℝ F (Or.inl ⟨z, hz, rfl⟩)
  have he : (0 : RVec d) ∈ T := by
    have hh := hst o ho
    rwa [std_sub, sub_self] at hh
  have hcube (x : RVec d) (hx : ∀ i, g x i ∈ Icc 0 (1/(d:ℝ))) : x ∈ T :=
    cube_mem hd hct he b (fun i ↦ subset_convexHull ℝ _ (hb i)) x hx
  have htr (z : ZVec d) (hz : standardLattice z ∈ T) : z+o ∈ P.pts := by
    apply hs
    rw [std_add]
    exact ht hz
  have hcv : Convex ℝ (g '' T) := hct.linear_image g.toLinearMap
  refine ⟨⟨o, ho, g, g '' T, q,
    (hf.isCompact_convexHull ℝ).image g.toLinearMap.continuous_of_finiteDimensional,
    hcv, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply convexHull_min _ hcv
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem g (hst z hz)
  · change g.toLinearMap '' convexHull ℝ F ⊆ _
    rw [LinearMap.image_convexHull]
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact norm_of_frame hd (hbox z hz)
  · intro x hx
    refine ⟨g.symm x, hcube _ ?_, g.apply_symm_apply x⟩
    rw [g.apply_symm_apply]
    exact core_coords q x (fun _ ↦ rfl) hx
  · intro x hx hl
    obtain ⟨z, rfl⟩ := (mem_transported _ _).mp hl
    exact ⟨z+o, htr z (g.injective.mem_set_image.mp hx), by rw [site, add_sub_cancel_right]⟩
  let u := P.pts.card + 1
  have hu : 0 < u := Nat.succ_pos _
  have hlu : P.pts.card < u ^ d := (Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow (by omega) _)
  exact ⟨_, packed_dual hd hu P hlu o g (fun z hz ↦ htr z (hcube _ hz))⟩

#print axioms frame_exists
end
end KiwiLean.P9a.Geometry
