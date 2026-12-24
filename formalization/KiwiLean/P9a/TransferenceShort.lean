import KiwiLean.P9a.TransferenceDual

/-! The elementary first-minimum transference bound in an arbitrary
finite-dimensional real inner product space. -/
namespace KiwiLean.P9a.Geometry
open Module Submodule
open scoped RealInnerProductSpace Matrix
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Short integral linear form, represented by its normal. -/
def ShortDual (L : Submodule ℤ E) (ρ : ℝ) : Prop :=
  ∃ y : E, y ≠ 0 ∧ ‖y‖ ≤ ρ ∧ ∀ x ∈ L, ∃ k : ℤ, ⟪y, x⟫ = k

private theorem norm_le_box {n : ℕ} (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {x : E} {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i, |e x i| ≤ r) :
    ‖x‖ ≤ Real.sqrt n * r := by
  rw [← e.norm_map x, EuclideanSpace.norm_eq]
  have h : (∑ i, ‖e x i‖ ^ 2) ≤ (n : ℝ) * r^2 := by
    calc
      _ ≤ ∑ _ : Fin n, r^2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
      _ = _ := by simp
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr])

variable [FiniteDimensional ℝ E]

private theorem coordinate_basis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : E ≃ₗ[ℝ] (Fin (finrank ℝ E) → ℝ)) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (Fin (finrank ℝ E) → ℝ),
      span ℤ (Set.range b) = L.map (e.toLinearMap.restrictScalars ℤ) := by
  let z := Module.finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
  let b := z.ofZLatticeBasis ℝ L
  refine ⟨b.map e, ?_⟩
  have hb : span ℤ (Set.range b) = L := z.ofZLatticeBasis_span ℝ
  rw [← hb, Submodule.map_span]
  change span ℤ (Set.range (e ∘ b)) = span ℤ (e '' Set.range b)
  rw [Set.range_comp]

/-- If no nonzero dual vector has norm at most ρ, there is a nonzero
primal vector of norm at most dim(E)/ρ. -/
theorem short_primal (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ρ : ℝ} (hρ : 0 < ρ) (hd : 0 < finrank ℝ E) (h : ¬ShortDual L ρ) :
    ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ≤ (finrank ℝ E : ℝ) / ρ := by
  let n := finrank ℝ E
  let : NeZero n := ⟨hd.ne'⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hd
  let e := (stdOrthonormalBasis ℝ E).repr
  let g : E ≃ₗ[ℝ] (Fin n → ℝ) := e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)
  obtain ⟨b, hb⟩ := coordinate_basis L g
  let r := Real.sqrt n / ρ
  have hr : 0 < r := by unfold r; positivity
  rcases box_alternative b hr with ⟨x, hx, h0, hx'⟩ | ⟨y, hy, hy', hp⟩
  · rw [hb] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨z, hz, fun he ↦ h0 (by rw [he, map_zero]), ?_⟩
    refine (norm_le_box e (x := z) hr.le hx').trans_eq ?_
    unfold r
    rw [← mul_div_assoc, Real.mul_self_sqrt hn.le]
  exfalso
  apply h
  have hy0 : g.symm y ≠ 0 := by simpa using hy
  refine ⟨g.symm y, hy0, ?_, ?_⟩
  · have hs : ∀ i, |e (g.symm y) i| ≤ r⁻¹ := by
      change ∀ i, |g (g.symm y) i| ≤ r⁻¹
      rwa [g.apply_symm_apply]
    refine (norm_le_box e (inv_nonneg.mpr hr.le) hs).trans_eq ?_
    unfold r
    have hp' : 0 < Real.sqrt n := by positivity
    field_simp
    rfl
  intro z hz
  have hz' : g z ∈ span ℤ (Set.range b) := by
    rw [hb]
    exact ⟨z, hz, rfl⟩
  obtain ⟨k, hk⟩ := hp _ hz'
  refine ⟨k, ?_⟩
  rw [← e.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change g z ⬝ᵥ g (g.symm y) = _
  rwa [g.apply_symm_apply]

#print axioms short_primal
end
end KiwiLean.P9a.Geometry
