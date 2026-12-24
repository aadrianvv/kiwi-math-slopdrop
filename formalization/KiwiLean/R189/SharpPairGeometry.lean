import KiwiLean.R189.SharpPeel
import KiwiLean.R189.MatchedGeometryOfPeels
import KiwiLean.R189.SharpEndpointWindow

/-!
# A matched primal/dual pair at the sharp scale
The actual local sharp peel is used twice. The pair retains the mass,
covolume and scale invariants and pays only the sharp endpoint window.
-/

namespace KiwiLean.R189.SharpPairGeometry

open Module MeasureTheory Set
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.MatchedProjection
  KiwiLean.R189.PrimitiveBasis KiwiLean.R189.WindingShellCore KiwiLean.R189.WindingShell
  KiwiLean.R189.IntrinsicProjection KiwiLean.R189.IntrinsicCovolume
  KiwiLean.R189.MatchedZeroLayer KiwiLean.R189.SecondPeelScales KiwiLean.R189.GaussianMoment KiwiLean.R189.PrimitiveDualLayers
  KiwiLean.R189.MatchedGeometryOfPeels KiwiLean.R189.SharpPeel
  KiwiLean.R189.SharpPeelScales KiwiLean.R189.SharpRadiusBudget KiwiLean.R189.SharpEndpointWindow

noncomputable section
universe u

set_option maxHeartbeats 1300000 in
theorem exists_sharp_matched_pair_rank (β : ℝ) (βPositive : 0 < β) (βLe : β ≤ 1 / 10) :
    ∃ h₀ : ℕ, 65536 ≤ h₀ ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
      {n : ℕ} {σ : ℝ}, h₀ + 1 ≤ finrank ℝ E → finrank ℝ E ≤ n →
      SharpEligible β n (finrank ℝ E) σ →
      (1 / 2 : ℝ) ≤ ZLattice.covolume L volume → ZLattice.covolume L volume ≤ 2 →
      theta L σ 0 ≤ 2 → theta (integralDual L) σ 0 ≤ 2 →
      let h := finrank ℝ E
      let D := ZLattice.covolume L volume
      let t := nextRadius (h - 1) (nextRadius h σ)
      let T := sharpWindowT β n h₀
      ∃ v ∈ goodShell L (sharpFirstWidth β σ), SaturatedLine L v.1 ∧
        (1 / T ≤ ‖(v.1 : E)‖ ∧ ‖(v.1 : E)‖ ≤ T) ∧
        let P := realNormalPlane (v.1 : E)
        let X := intrinsicProject L (v.1 : E)
        let _ : MeasurableSpace P := borel P
        let _ : BorelSpace P := ⟨rfl⟩
        ∃ w ∈ goodShell (integralDual X) (secondWidth h ‖(v.1 : E)‖ D),
          SaturatedLine (integralDual X) w.1 ∧
          (1 / T ≤ 1 / ‖(w.1 : P)‖ ∧ 1 / ‖(w.1 : P)‖ ≤ T) ∧
          let Q := realNormalPlane (w.1 : P)
          let Y := intrinsicZeroLayer X (w.1 : P)
          let _ : MeasurableSpace Q := borel Q
          let _ : BorelSpace Q := ⟨rfl⟩
          finrank ℝ Q = h - 2 ∧ DiscreteTopology Y ∧
          Submodule.span ℝ (Y : Set Q) = ⊤ ∧ SharpEligible β n (finrank ℝ Q) t ∧
          theta Y t 0 ≤ 2 ∧ theta (integralDual Y) t 0 < 2 ∧
          ZLattice.covolume Y volume = D * ‖(w.1 : P)‖ / ‖(v.1 : E)‖ ∧
          (1 / 2 : ℝ) ≤ ZLattice.covolume Y volume ∧ ZLattice.covolume Y volume ≤ 2 := by
  obtain ⟨h₀, h₀Large, peel⟩ := exists_sharp_one_peel_rank β βPositive βLe
  refine ⟨h₀, h₀Large, ?_⟩
  intro E _ _ _ _ _ L _ _ n σ hLarge hBudget hEligible Dlo Dhi massL massDual h D t T
  have hLarge' : h₀ + 1 ≤ h := hLarge
  have hFour : 4 ≤ h := by omega
  have nPositive : 0 < n := by omega
  have nRealPositive : 0 < (n : ℝ) := by exact_mod_cast nPositive
  have σPositive : 0 < σ :=
    (div_pos (mul_pos (Real.exp_pos _) (sharpStart_pos β n)) (pow_pos nRealPositive 2)).trans_le
      (sharpEligible_uniform_lower nPositive hEligible)
  have σStart := sharpEligible_le_start hEligible
  have σCap : σ ≤ sharpCap β h := σStart.trans (sharpStart_le_cap βPositive hBudget)
  have σLe : σ ≤ 1 := (σStart.trans (min_le_left _ _)).trans (by norm_num)
  obtain ⟨blo, bhi⟩ := sharpFirstWidth_in_band β σPositive
  obtain ⟨v, vShell, _, vPrimitive, firstMass, firstDualMass⟩ :=
    peel L (by omega : h₀ ≤ h) σPositive σCap blo bhi
      ((by norm_num : (1/10 : ℝ) ≤ 1/2).trans Dlo) massL massDual
  let P := realNormalPlane (v.1 : E)
  let X := intrinsicProject L (v.1 : E)
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  have vz : (v.1 : E) ≠ 0 := fun hz => v.2 (Subtype.ext hz)
  let : DiscreteTopology X := intrinsicProject_discrete L v.1 vz
  let : IsZLattice ℝ X := intrinsicProject_isZLattice L v.1 vz
  let : DiscreteTopology (integralDual X) := integralDual_discrete X
  let : IsZLattice ℝ (integralDual X) := integralDual_isZLattice X
  let a := ‖(v.1 : E)‖
  have firstRank : finrank ℝ P = h - 1 := realNormalPlane_finrank vz
  have firstD : ZLattice.covolume X volume = D / a :=
    intrinsicProject_covolume_eq L vz vPrimitive
  have dualD : ZLattice.covolume (integralDual X) volume = a / D := by
    rw [integralDual_covolume_eq_inv X, firstD, inv_div]
  have aLo : shellRadius h (sharpFirstWidth β σ) / 2 ≤ a := vShell.1
  have aHi : a ≤ 2 * shellRadius h (sharpFirstWidth β σ) := vShell.2
  have nextGate : (1 / 10 : ℝ) ≤ ZLattice.covolume (integralDual X) volume := by
    rw [dualD]
    exact (sharp_intermediate_dual_det_lower βPositive σPositive σLe hFour Dlo Dhi aLo).le
  obtain ⟨blo₂, bhi₂⟩ := sharp_second_width_in_band βPositive βLe σPositive hFour Dlo Dhi aLo aHi
  have sPos := nextRadius_pos (h := h) σPositive
  have sCap : nextRadius h σ ≤ sharpCap β (finrank ℝ P) :=
    nextRadius_le_cap βPositive σPositive (by omega) σCap
  have both : theta (integralDual (integralDual X)) (nextRadius h σ) 0 ≤ 2 := by
    rw [integralDual_integralDual X]
    exact firstMass.le
  obtain ⟨w, wShell, _, wPrimitive, secondMass, secondDualMass⟩ :=
    peel (integralDual X) (by omega : h₀ ≤ finrank ℝ P) sPos sCap blo₂ bhi₂
      nextGate firstDualMass both
  have secondCenter : shellRadius (finrank ℝ P) (secondWidth h a D) = a / D := by
    rw [firstRank]
    exact second_shellRadius_eq (by omega) a D
  have bw : a / D / 2 ≤ ‖(w.1 : P)‖ ∧ ‖(w.1 : P)‖ ≤ 2 * (a / D) := by
    change shellRadius (finrank ℝ P) (secondWidth h a D) / 2 ≤ ‖(w.1 : P)‖ ∧
      ‖(w.1 : P)‖ ≤ 2 * shellRadius (finrank ℝ P) (secondWidth h a D) at wShell
    simpa only [secondCenter] using wShell
  obtain ⟨endpointV, endpointW⟩ := sharp_pair_endpoints_in_window (h₀ := h₀)
    βPositive hFour hBudget hEligible Dlo Dhi aLo aHi
    (by convert bw.1 using 1; ring) (by convert bw.2 using 1; ring)
  refine ⟨v, vShell, vPrimitive, endpointV, w, wShell, wPrimitive, endpointW, ?_⟩
  have geom := intrinsic_matched_geometry L v vPrimitive (by omega) t
  have hasSecondPrimal : theta (intrinsicProject (integralDual X) (w.1 : P)) t 0 < 2 := by
    simpa only [t, ← firstRank] using secondMass
  have hasSecondDual : theta (integralDual (intrinsicProject (integralDual X) (w.1 : P))) t 0 ≤ 2 := by
    simpa only [t, ← firstRank] using secondDualMass
  obtain ⟨rank, dis, span, mp, md, eqD, dlo, dhi⟩ :=
    geom w wShell wPrimitive hasSecondPrimal hasSecondDual
  exact ⟨rank, dis, span, rank.symm ▸ sharpEligible_next_pair (by omega) hBudget hEligible,
    mp, md, eqD, dlo, dhi⟩

end
end KiwiLean.R189.SharpPairGeometry
