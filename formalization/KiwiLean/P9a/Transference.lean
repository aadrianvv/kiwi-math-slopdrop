import KiwiLean.P9a.TransferenceProjection

/-! Polynomial transference by orthogonal projection. -/
namespace KiwiLean.P9a.Geometry
open Module Submodule
noncomputable section

private theorem cover_dim {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = d → ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
        ¬ShortDual L ρ → ∀ x : E, ∃ z ∈ L, ‖x - z‖ ≤ (d : ℝ)^2 / ρ := by
  induction d with
  | zero =>
    intro E _ _ _ hd L _ _ _ x
    have hs : Subsingleton E := Module.finrank_zero_iff.mp hd
    exact ⟨0, L.zero_mem, by simp [Subsingleton.elim x (0 : E)]⟩
  | succ d ih =>
    intro E _ _ _ hd L _ _ h x
    obtain ⟨v, hv, hn, hb⟩ := short_primal L hρ (by omega) h
    rw [hd] at hb
    let U := (ℝ ∙ v)ᗮ
    have hdim : finrank ℝ U = d := by
      let : Fact (finrank ℝ E = d + 1) := ⟨hd⟩
      exact finrank_orthogonal_span_singleton hn
    let : DiscreteTopology (projected L U) := projected_discrete L hv
    let : IsZLattice ℝ (projected L U) := projected_lattice L U
    have hh : ¬ShortDual (projected L U) ρ := mt (shortDual_of_projection L U) h
    obtain ⟨_, ⟨z, hz, rfl⟩, hclose⟩ := ih hdim (projected L U) hh (U.orthogonalProjectionOnto x)
    change ‖U.orthogonalProjectionOnto x - U.orthogonalProjectionOnto z‖ ≤ _ at hclose
    rw [← map_sub] at hclose
    obtain ⟨k, hk⟩ := round_along v (x - z)
    refine ⟨z + k • v, L.add_mem hz (L.smul_mem k hv), ?_⟩
    rw [← sub_sub]
    refine hk.trans ((add_le_add hclose hb).trans ?_)
    rw [← add_div, Nat.cast_succ]
    exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) hρ.le

/-- Absence of a short dual normal gives a covering-radius bound. -/
theorem cover_of_no_short_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ρ : ℝ} (hρ : 0 < ρ) (h : ¬ShortDual L ρ) (x : E) :
    ∃ z ∈ L, ‖x - z‖ ≤ (finrank ℝ E : ℝ)^2 / ρ :=
  cover_dim hρ _ rfl L h x

/-- A lattice-free closed ball has a nonzero integral linear form of controlled norm. -/
theorem dual_of_empty_ball {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {x : E} {r : ℝ} (hr : 0 < r) (h : ∀ z ∈ L, r < ‖x - z‖) :
    ShortDual L ((finrank ℝ E : ℝ)^2 / r) := by
  have hd : 0 < finrank ℝ E := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨x, fun hx ↦ by simpa [hx, not_lt.mpr hr.le] using h 0 L.zero_mem⟩
  have hp : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr hd
  by_contra hn
  obtain ⟨z, hz, hh⟩ := cover_of_no_short_dual L (by positivity) hn x
  exact (h z hz).not_ge (hh.trans_eq (by field_simp))

#print axioms cover_of_no_short_dual
#print axioms dual_of_empty_ball
end
end KiwiLean.P9a.Geometry
