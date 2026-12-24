import KiwiLean.R189.IntrinsicProjection

/-!
# R189: shortest-vector geometry at the bounded-rank stop

`PROOF.md` §3, bounded-rank paragraph (line 313 in the immutable research
source). The closest integral translate of a lift changes only its
longitudinal coordinate; that coordinate can be kept within half a
shortest-vector length. The transverse minimum thus loses at most
`√3/2` per one-sided projection. The dual minimum does not decrease.
-/

noncomputable section

open scoped InnerProductSpace
open KiwiLean.R189.PrimitiveBasis KiwiLean.R189.MatchedProjection
open KiwiLean.R189.LatticeWindings KiwiLean.R189.IntrinsicProjection

namespace KiwiLean.R189.ShortestProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A shortest nonzero lattice element. All norm comparisons use the
ambient Euclidean norm, not any norm on a model of its coordinates. -/
def IsShortest {L : Submodule ℤ E} (v : L) : Prop :=
  v ≠ 0 ∧ ∀ x : L, x ≠ 0 → ‖(v : E)‖ ≤ ‖(x : E)‖

omit [InnerProductSpace ℝ E] in
theorem IsShortest.coe_ne_zero {L : Submodule ℤ E} {v : L}
    (shortest : IsShortest v) : (v : E) ≠ 0 :=
  fun zero => shortest.1 (Subtype.ext zero)

/-- Closed bounded balls meet a discrete subgroup in a finite set.
Minimizing in the ball of any nonzero lattice element attains the
unrestricted first minimum. -/
theorem exists_isShortest [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [Nontrivial L] : ∃ v : L, IsShortest v := by
  obtain ⟨p, pNonzero⟩ := exists_ne (0 : L)
  let ballPoints : Set E := Metric.closedBall 0 ‖(p : E)‖ ∩ (L : Set E)
  have ballFinite : ballPoints.Finite := by
    change (Metric.closedBall (0 : E) ‖(p : E)‖ ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  let candidates : Set L := {x | x ≠ 0 ∧ ‖(x : E)‖ ≤ ‖(p : E)‖}
  have candidateFinite : candidates.Finite := by
    apply (ballFinite.preimage (Subtype.val_injective : Function.Injective ((↑) : L → E)).injOn).subset
    intro x hx
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2, x.property⟩
  obtain ⟨v, vCandidate, minimal⟩ := Set.exists_min_image candidates
    (fun x => ‖(x : E)‖) candidateFinite ⟨p, pNonzero, le_rfl⟩
  refine ⟨v, vCandidate.1, fun x xNonzero => ?_⟩
  by_cases inside : ‖(x : E)‖ ≤ ‖(p : E)‖
  · exact minimal x ⟨xNonzero, inside⟩
  · exact vCandidate.2.trans (le_of_not_ge inside)

/-- A shortest vector is itself the positive primitive generator on its
line: a larger positive multiple has strictly larger length. -/
theorem IsShortest.saturated {L : Submodule ℤ E} [DiscreteTopology L] {v : L}
    (shortest : IsShortest v) : SaturatedLine L v := by
  obtain ⟨u, k, uNonzero, uPrimitive, kPositive, multiple⟩ :=
    exists_positive_primitive_generator v shortest.coe_ne_zero
  have normPositive : 0 < ‖(u : E)‖ := norm_pos_iff.mpr uNonzero
  have normMultiple : ‖(v : E)‖ = (k : ℝ) * ‖(u : E)‖ := by
    rw [multiple, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have normInequality := shortest.2 u (fun h => uNonzero (by simp only [h, Submodule.coe_zero]))
  rw [normMultiple] at normInequality
  have kLeReal : (k : ℝ) ≤ 1 := by
    apply le_of_mul_le_mul_right _ normPositive
    simpa only [one_mul] using normInequality
  have kLe : k ≤ 1 := by exact_mod_cast kLeReal
  have kOne : k = 1 := by omega
  have equalVectors : v = u := Subtype.ext (by simpa only [kOne, Nat.cast_one, one_smul] using multiple)
  exact equalVectors.symm ▸ uPrimitive

/-- The centered lift of a point in the projected lattice has normal
length at most half the vector length; the square penalty is a quarter. -/
theorem exists_centered_lift {L : Submodule ℤ E} (v : L) (vNonzero : (v : E) ≠ 0)
    (p : intrinsicProject L (v : E)) :
    ∃ x : L, transverse (v : E) (x : E) = (p.1 : E) ∧
      ‖(x : E)‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖(v : E)‖ ^ 2 / 4 := by
  obtain ⟨y, yMem, projected⟩ := mem_project.mp (show (p.1 : E) ∈ project (v : E) L from p.2)
  let c : ℝ := ⟪(v : E), y⟫_ℝ / ‖(v : E)‖ ^ 2
  let m : ℤ := ⌊c + 1 / 2⌋
  let x : L := ⟨y, yMem⟩ - m • v
  have xEq : (x : E) = y - (m : ℝ) • (v : E) := by
    simp only [x, Submodule.coe_sub, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ]
  refine ⟨x, ?_, ?_⟩
  · rw [xEq, transverse_sub_smul vNonzero, projected]
  have halfBound : |c - (m : ℝ)| ≤ 1 / 2 := by
    have below := Int.floor_le (c + 1 / 2)
    have above := Int.lt_floor_add_one (c + 1 / 2)
    change (m : ℝ) ≤ c + 1 / 2 at below
    change c + 1 / 2 < (m : ℝ) + 1 at above
    exact abs_le.mpr ⟨by linarith only [below], by linarith only [above]⟩
  have normalEq : ⟪(v : E), y⟫_ℝ / ‖(v : E)‖ - (m : ℝ) * ‖(v : E)‖ =
      (c - (m : ℝ)) * ‖(v : E)‖ := by
    dsimp only [c]
    field_simp [norm_ne_zero_iff.mpr vNonzero]
  have absoluteNormal : |(c - (m : ℝ)) * ‖(v : E)‖| ≤ (1 / 2) * ‖(v : E)‖ := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right halfBound (norm_nonneg _)
  have squareNormal :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _))).mpr
      absoluteNormal
  rw [sq_abs] at squareNormal
  rw [xEq, norm_sq_split vNonzero, projected, normalEq]
  change ‖(p.1 : E)‖ ^ 2 + _ ≤ ‖(p.1 : E)‖ ^ 2 + _
  apply add_le_add_right
  calc
    _ ≤ ((1 / 2) * ‖(v : E)‖) ^ 2 := squareNormal
    _ = _ := by ring

/-- The actual `√3/2` lower bound after projecting along a shortest
vector, for every nonzero point of the next intrinsic lattice. -/
theorem projected_norm_lower {L : Submodule ℤ E} {v : L} (shortest : IsShortest v)
    (p : intrinsicProject L (v : E)) (pNonzero : p ≠ 0) :
    (Real.sqrt 3 / 2) * ‖(v : E)‖ ≤ ‖p.1‖ := by
  obtain ⟨x, projected, centered⟩ := exists_centered_lift v shortest.coe_ne_zero p
  have xNonzero : x ≠ 0 := by
    intro zero
    apply pNonzero
    apply Subtype.ext
    apply Subtype.ext
    simpa only [zero, Submodule.coe_zero, map_zero] using projected.symm
  have minNorm := shortest.2 x xNonzero
  have minSquare := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr minNorm
  have squareBound : (Real.sqrt 3 / 2 * ‖(v : E)‖) ^ 2 ≤ ‖p.1‖ ^ 2 := by
    calc
      _ = 3 * ‖(v : E)‖ ^ 2 / 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        ring
      _ ≤ _ := by linarith only [minSquare, centered]
  exact (sq_le_sq₀ (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    (norm_nonneg _)) (norm_nonneg _)).mp squareBound

/-- The next intrinsic dual embeds isometrically into the old dual.
Thus an arbitrary positive lower floor on nonzero dual norms persists
without an additional Gaussian hypothesis or a loss in the radius. -/
theorem projected_dual_norm_lower {L : Submodule ℤ E} {v : E} (vNonzero : v ≠ 0)
    {floor : ℝ} (previous : ∀ q : integralDual L, q ≠ 0 → floor ≤ ‖q.1‖)
    (p : integralDual (intrinsicProject L v)) (pNonzero : p ≠ 0) :
    floor ≤ ‖p.1‖ := by
  have pointInImage : (p.1 : E) ∈
      (integralDual (intrinsicProject L v)).map ((realNormalPlane v).subtype.restrictScalars ℤ) :=
    ⟨p.1, p.2, rfl⟩
  rw [intrinsicDual_map_subtype L vNonzero] at pointInImage
  let q : integralDual L := ⟨p.1, pointInImage.1⟩
  apply previous q
  intro zero
  apply pNonzero
  exact Subtype.ext (Subtype.ext (congrArg (fun x : integralDual L => (x : E)) zero))

end KiwiLean.R189.ShortestProjection
