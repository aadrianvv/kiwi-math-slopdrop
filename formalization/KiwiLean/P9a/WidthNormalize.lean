import Mathlib.Analysis.Normed.Module.Convex
import KiwiLean.P9a.WidthFrame

/-! Width normalization, including polytopes whose affine span is proper.
Tiny auxiliary directions make the maximizing frame nonsingular, and the
thickening is chosen to introduce no new lattice point. -/
namespace KiwiLean.P9a.Geometry
open Set Module Wave2_6 Metric
noncomputable section

variable {d : ℕ}

theorem std_add (x y : ZVec d) :
    standardLattice (x+y) = standardLattice x + standardLattice y := by
  funext i
  exact Int.cast_add _ _

theorem std_sub (x y : ZVec d) :
    standardLattice (x-y) = standardLattice x - standardLattice y := by
  funext i
  exact Int.cast_sub _ _

theorem lattice_buffer (P : Poly d) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, standardLattice z ∈ cthickening r P.hull → z ∈ P.pts := by
  have he : Topology.IsClosedEmbedding (@standardLattice d) :=
    Topology.IsClosedEmbedding.piMap fun _ : Fin d ↦ Real.isClosedEmbedding_intCast
  let W := {z : ZVec d | z ∉ P.pts}
  have hc : IsClosed (standardLattice '' W) := he.isClosedMap W (isClosed_discrete _)
  have hs : P.hull ⊆ (standardLattice '' W)ᶜ := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact hz (P.sat z hx)
  obtain ⟨r, hr, h⟩ := P.compact.exists_cthickening_subset_open hc.isOpen_compl hs
  refine ⟨r, hr, ?_⟩
  intro z hz
  by_contra hn
  exact h hz ⟨z, hn, rfl⟩

set_option maxHeartbeats 500000 in
/-- Translate by one lattice point and choose coordinates such that every
remaining lattice point of P is in the unit box, and the positive cube of
side 1/d contains only lattice points of the translated P. -/
theorem normalize_trace (hd : 0 < d) (P : Poly d) {o : ZVec d} (ho : o ∈ P.pts) :
    ∃ g : RVec d ≃ₗ[ℝ] RVec d,
      (∀ z ∈ P.pts, ∀ i, |g (standardLattice (z-o)) i| ≤ 1) ∧
      ∀ z : ZVec d, (∀ i, g (standardLattice z) i ∈ Icc 0 (1/(d : ℝ))) → z+o ∈ P.pts := by
  obtain ⟨r, hr, hs⟩ := lattice_buffer P
  let K := (fun x ↦ x + standardLattice o) ⁻¹' cthickening r P.hull
  have hc : Convex ℝ K := (P.convex.cthickening r).translate_preimage_left _
  have h0 : (0 : RVec d) ∈ K := by
    change 0 + standardLattice o ∈ cthickening r P.hull
    rw [zero_add]
    exact self_subset_cthickening (δ := r) P.hull ((P.mem_hull o).mpr ho)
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
  refine ⟨b.equivFun, fun z hz ↦ hbox _ (Or.inl ⟨z, hz, rfl⟩), ?_⟩
  intro z hz
  apply hs
  rw [std_add]
  exact cube_mem hd hc h0 b (fun i ↦ hk (hb i)) _ hz

#print axioms normalize_trace
end
end KiwiLean.P9a.Geometry
