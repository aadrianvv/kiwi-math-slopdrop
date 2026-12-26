import KiwiLean.S0003.SurfacePower
import KiwiLean.S0003.MeshBound
import KiwiLean.S0003.LexLattice

/-! The finite-window inequalities for the lexicographic
representative of a lattice hit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

def lexChance (β c : ℝ) := noHit ν F β (earlier d c)

variable (C : Continuous F)

include C in
omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
lemma forms_bound : ∃ D : ℝ, 0 < D ∧ ∀ θ, ‖F θ‖ ≤ D := by
  obtain ⟨K,b⟩ := isCompact_univ.bddAbove_image C.norm.continuousOn
  exact ⟨max 1 K,one_pos.trans_le (le_max_left _ _),fun θ =>
    (b (mem_image_of_mem _ (mem_univ θ))).trans (le_max_right _ _)⟩

omit [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] in
lemma proj_bound {D L : ℝ} (p : 0 < D) (b : ∀ θ, ‖F θ‖ ≤ D)
    {x : Coord d} (h : ‖x‖ ≤ L+1) (θ : Θ) : |F θ x| ≤ D*(L+1) := by
  rw [←Real.norm_eq_abs]
  exact ((F θ).le_opNorm x).trans (mul_le_mul (b θ) h (norm_nonneg _) p.le)

variable {β D c L : ℝ} (bp : 0 ≤ β) (p : 0 < D) (b : ∀ θ, ‖F θ‖ ≤ D)
    (cp : 0 < c) (l : 0 < L)
include C bp p b cp l

theorem cube_upper :
    sideCount c L ^ d * lexChance ν F β c ≤
      lowerPowers (β*(D*(L+1))) d + L^d * cellDensity ν F β := by
  have K : ∀ x, Continuous (fun t => F t x) := fun x => C.clm_apply continuous_const
  have g : ∀ θ, ∀ x ∈ cube d L, |F θ x| ≤ D*(L+1) :=
    fun θ _ hx => proj_bound F p b (cube_bound l.le hx) θ
  have H := mesh_upper ν F (labels d c L) (site c) K bp (show 0 < D*(L+1) by positivity) g (site_in_cube cp)
    (fun i _ => earlier_subset _ i)
  have J := (window_intensity ν F K bp (show 0 < D*(L+1) by positivity) (Q := cube d L) (rect_sigma (rectangle_open _ _))
    (rectangle_open _ _) (rectangle_convex _ _) g).2
  rw [labels_card d cp l] at H
  rw [cube_volume l.le] at J
  exact H.trans J

theorem cube_lower (h : c < L) :
    expectedCells ν F β (D*(L+1)) (grid d c L) ≤
      Fintype.card (Face d) * faceCharge d β D (cellDensity ν F β) L +
        ((labels d c L).card : ℝ) * lexChance ν F β c := by
  have K : ∀ x, Continuous (fun t => F t x) := fun x => C.clm_apply continuous_const
  have g : ∀ θ, ∀ x ∈ cube d L, |F θ x| ≤ D*(L+1) :=
    fun θ _ hx => proj_bound F p b (cube_bound l.le hx) θ
  have a : ∀ j : Face d, ∀ θ, ∀ x ∈ slab L j, |F θ x| ≤ D*(L+1) :=
    fun _ θ _ hx => proj_bound F p b (slab_bound l.le hx) θ
  have H := mesh_lower ν F (labels d c L) (site c) K bp (show 0 < D*(L+1) by positivity) g (site_in_cube cp)
    (labels_nonempty cp h) (fun i _ => all_earlier cp i) a cube_crossing
  apply H.trans
  apply add_le_add _ le_rfl
  rw [←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  have J := (window_intensity ν F K bp (show 0 < D*(L+1) by positivity) (Q := slab L j) (rect_sigma (rectangle_open _ _))
    (rectangle_open _ _) (rectangle_convex _ _) (a j)).2
  rw [slab_volume l.le] at J
  exact J

end Arrangement
end KiwiLean.S0003
