import KiwiLean.R189.SharpBasisInduction
import KiwiLean.R189.SharpExponentArithmetic
import KiwiLean.R189.CoarseAllLattices

/-! # The sharp global Seysen bound conditional on Gaussian initialization

The conditional input is stated only on the normalized minimum-slope
factors. This file does not claim or assume it as a Lean axiom.
-/

namespace KiwiLean.R189.SharpConditionalSeysen

open Module MeasureTheory
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.MatchedProjection
  KiwiLean.R189.PrimitiveProjection KiwiLean.R189.MinimumSlope KiwiLean.R189.StableMinima
  KiwiLean.R189.FactorDilation KiwiLean.R189.MatchedBasisGramSchmidt
  KiwiLean.R189.StableFiltration KiwiLean.R189.MatchedRankInduction
  KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpRadiusBudget
  KiwiLean.R189.SharpEndpointWindow KiwiLean.R189.SharpBasisInduction
  KiwiLean.R189.SharpExponentArithmetic KiwiLean.R189.GramSchmidtCoordinates
  KiwiLean.R189.ActualSeysenEndpoint

noncomputable section
universe u

def SharpInitialization : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (X : Submodule ℤ F) [DiscreteTopology X] [IsZLattice ℝ X] (P : PrimitivePlane X),
    0 < finrank ℝ P.1 →
    (∀ Q : PrimitivePlane X, 0 < finrank ℝ Q.1 → normalizedSlope X P ≤ normalizedSlope X Q) →
    ∀ positive : 0 < normalizedSlope X P,
      let N := normalizedLattice (latticeIn X P.1) (normalizedSlope X P) positive
      let radius := reverseMinkowskiRadius (finrank ℝ P.1)
      theta N radius 0 ≤ 3 / 2 ∧ theta (integralDual N) radius 0 ≤ 3 / 2

private theorem restore_factor_window {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    {α : ℝ} (positive : 0 < α) {lo hi : ℝ}
    (window : HasBoundedGSBasis (normalizedLattice M α positive) lo hi) :
    HasBoundedGSBasis M (α * lo) (α * hi) := by
  let N := normalizedLattice M α positive
  let e := ZLattice.comap_equiv ℝ M (dilation (E := E) α positive).toLinearEquiv
  obtain ⟨k, b, bWindow⟩ := window
  let c := b.map e.symm
  let f : Fin k → E := fun i => b i
  have scaled : (fun i => (c i : E)) = fun i => α • f i := by
    funext i
    have equal := congrArg (fun x : N => (x : E)) (e.apply_symm_apply (b i))
    have equal' : (dilation α positive).symm (c i : E) = f i := equal
    have byDilation := congrArg (fun x : E => dilation α positive x) equal'
    rwa [ContinuousLinearEquiv.apply_symm_apply, dilation_apply] at byDilation
  refine ⟨k, c, fun i => ?_⟩
  have lengths : gsLength c i = α * gsLength b i := by
    change ‖InnerProductSpace.gramSchmidt ℝ (fun j => (c j : E)) i‖ = _
    rw [scaled, gramSchmidt_const_smul, norm_smul, Real.norm_of_nonneg positive.le]
    rfl
  rw [lengths]
  exact ⟨mul_le_mul_of_nonneg_left (bWindow i).1 positive.le,
    mul_le_mul_of_nonneg_left (bWindow i).2 positive.le⟩

/- The fixed-beta quantitative family before absorbing the logarithm. -/
set_option maxHeartbeats 1500000 in
theorem sharp_polylog_seysen_of_initialization (initialized : SharpInitialization.{u})
    {β : ℝ} (βPositive : 0 < β) (βLe : β ≤ 1 / 10) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], 0 < finrank ℝ E →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
        ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤ C * (finrank ℝ E : ℝ) ^ (16 + 4 * β) *
          (Real.log ((finrank ℝ E : ℝ) + 2)) ^ (2 + 2 / β) := by
  obtain ⟨h₀, _, window⟩ := exists_sharp_basis_window_rank β βPositive βLe
  let K := sharpWindowConstant β h₀
  have hK : 0 < K := sharpWindowConstant_pos β h₀
  refine ⟨4 * (2 : ℝ) ^ 10 * K ^ 2, by positivity, ?_⟩
  intro E _ _ _ L _ _ nPositive
  let n := finrank ℝ E
  let T := sharpWindowT β n h₀
  have tPos : 0 < T := sharpWindowT_pos βPositive nPositive h₀
  have fw (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (X : Submodule ℤ F) [DiscreteTopology X] [IsZLattice ℝ X]
      (P : PrimitivePlane X) (pPositive : 0 < finrank ℝ P.1) (budget : finrank ℝ P.1 ≤ n)
      (minimum : ∀ Q : PrimitivePlane X, 0 < finrank ℝ Q.1 → normalizedSlope X P ≤ normalizedSlope X Q) :
      HasBoundedGSBasis (latticeIn X P.1) (normalizedSlope X P * (1 / T))
        (normalizedSlope X P * T) := by
    let S := P.1
    let M := latticeIn X S
    let α := normalizedSlope X P
    let : MeasurableSpace S := borel S
    let : BorelSpace S := ⟨rfl⟩
    have αPos : 0 < α := Real.rpow_pos_of_pos (primitiveCovolume_pos X P) _
    let N := normalizedLattice M α αPos
    have detPower : ZLattice.covolume M volume = α ^ finrank ℝ S :=
      (normalizedSlope_pow_eq_covolume X P pPositive).symm
    have detOne : ZLattice.covolume N volume = 1 := by
      change ZLattice.covolume (normalizedLattice M α αPos) volume = 1
      rw [normalizedLattice_covolume, detPower,
        ← mul_pow, inv_mul_cancel₀ αPos.ne', one_pow]
    obtain ⟨primal, dual⟩ := initialized F X P pPositive minimum αPos
    obtain ⟨mp, md⟩ := initialize_sharp_masses N βPositive βLe n pPositive budget primal dual
    have nw : HasBoundedGSBasis N (1 / T) T :=
      window N nPositive budget (sharpEligible_initial β n (finrank ℝ S))
        (by rw [detOne]; norm_num) (by rw [detOne]; norm_num) mp md
    exact restore_factor_window M αPos nw
  obtain ⟨k, b, slopes, mono, cert⟩ :=
    exists_ordered_scaled_gs_basis_of_factor_window n (1 / T) T fw E L le_rfl
  have kEq : k = n := by
    change k = finrank ℝ E
    rw [← ZLattice.rank ℝ L, Module.finrank_eq_card_basis b, Fintype.card_fin]
  subst k
  have len (i : Fin n) : length (b.ofZLatticeBasis ℝ) i = gsLength b i := by
    unfold length gsLength
    congr 1
    congr 1
    funext j
    exact b.ofZLatticeBasis_apply ℝ L j
  have ratio (a c : Fin n) (before : a ≤ c) :
      length (b.ofZLatticeBasis ℝ) a / length (b.ofZLatticeBasis ℝ) c ≤ T ^ 2 := by
    rw [len, len]
    have pc := (cert c).1
    have gcPos := (mul_pos pc (one_div_pos.mpr tPos)).trans_le (cert c).2.2.1
    apply (div_le_iff₀ gcPos).mpr
    calc
      _ ≤ slopes a * T := (cert a).2.2.2
      _ ≤ slopes c * T := mul_le_mul_of_nonneg_right (mono before) tPos.le
      _ = T ^ 2 * (slopes c * (1 / T)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (cert c).2.2.1 (sq_nonneg _)
  obtain ⟨c, hc⟩ := exists_actual_sheared_basis b (sq_nonneg T) ratio
  have scalar := sharp_shear_scalar_le_polylog (β := β) (K := K) nPositive
  have logExponent : 2 * ((1 + β) / β) = 2 + 2 / β := by
    field_simp
    ring
  rw [logExponent] at scalar
  exact ⟨c, fun i => (hc i).trans scalar⟩


set_option maxHeartbeats 1500000 in
theorem sharp_polynomial_seysen_of_initialization (initialized : SharpInitialization.{u})
    {ε : ℝ} (εPositive : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L], 0 < finrank ℝ E →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i,
        ‖(b i : E)‖ * ‖dualAmbientBasis b i‖ ≤ C * (finrank ℝ E : ℝ) ^ (16 + ε) := by
  let β := betaForEpsilon ε
  have hβ : 0 < β := betaForEpsilon_pos εPositive
  have hb := betaForEpsilon_le_tenth ε
  have hsmall : 4 * β ≤ ε / 2 := by
    have h : β ≤ ε / 8 := min_le_right _ _
    linarith
  obtain ⟨C, hC, all⟩ := sharp_polylog_seysen_of_initialization initialized hβ hb
  obtain ⟨D, hD, logBound⟩ := exists_polylog_le_rank_power
    (p := 2 + 2 / β) (δ := ε / 2) (by positivity) (by positivity)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro E _ _ _ L _ _ hn
  obtain ⟨b, hb'⟩ := all E L hn
  refine ⟨b, fun i => (hb' i).trans ?_⟩
  let x : ℝ := finrank ℝ E
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (finrank ℝ E : ℝ)
    exact_mod_cast (show 1 ≤ finrank ℝ E from hn)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hcoeff : 0 ≤ C * x ^ (16 + 4 * β) := mul_nonneg hC.le (Real.rpow_nonneg hx0.le _)
  calc
    _ ≤ (C * x ^ (16 + 4 * β)) * (D * x ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left (logBound (finrank ℝ E) hn) hcoeff
    _ = (C * D) * (x ^ (16 + 4 * β) * x ^ (ε / 2)) := by ac_rfl
    _ = (C * D) * x ^ (16 + 4 * β + ε / 2) := by rw [← Real.rpow_add hx0]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (mul_nonneg hC.le hD.le)

end
end KiwiLean.R189.SharpConditionalSeysen
