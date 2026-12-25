import KiwiLean.R007.OrdinaryPermanentOuter
import KiwiLean.R007.OrdinaryRetainedPrice

/-! Removing the retained soft wall for every nonnegative threshold.
We work with the same permanent sampler for the entire threshold family. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def ordinaryFullMass (m : ℕ) (M : ℝ) (b : ℕ → ℝ) : ℝ :=
  if mp : 0 < M then (pairLaw (expTilt M mp) m).real (ordinaryEarlyComparison m m b) else 0

theorem ordinary_early_sub {m : ℕ} {b : ℕ → ℝ} (bp : ∀ k ≤ m, 0 ≤ b k) :
    ordinaryEarlyComparison m m b ⊆ event m := by
  intro v hv
  apply (accepted_iff v).mpr
  intro k hk
  by_cases z : k = 0
  · subst k
    simp [rdgap,KiwiLean.R007.cappedMass]
  exact (bp k hk).trans (hv k (Nat.pos_of_ne_zero z) hk)

theorem ordinary_mass_zero (m : ℕ) {M : ℝ} (mp : 0 < M) :
    ordinaryFullMass m M (fun _ => 0) = signPrice mp m := by
  have E : ordinaryEarlyComparison m m (fun _ => 0) = event m :=
    Subset.antisymm (ordinary_early_sub (fun _ _ => le_rfl))
      (fun v hv k _ hk => (accepted_iff v).mp hv k hk)
  rw [ordinaryFullMass,dite_eq_left mp,E]
  rfl

theorem ordinary_wall_error {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r : ℝ} (ar : 1/sqrt 2 < r) (r1 : r < 1) (br : packetGain < r) :
    ∃ K q : ℝ, 0 ≤ K ∧ 0 ≤ q ∧ q < 1 ∧ ∀ {m : ℕ}, 0 < m →
      ∀ {M : ℝ}, 0 < M → (m : ℝ) ≤ M → 1 ≤ log ((m : ℝ)+1) →
      ∀ (j : ℕ) (b : ℕ → ℝ), (∀ k ≤ m, 0 ≤ b k) →
      let T := log ((m : ℝ)+1)
      let Z := P.real {z | ∀ i : ℚ, J (interior T (grid T i)) z ≤ 0}
      |ordinaryFullMass m M b - ordinaryRetainedMass J (2^j) (-log r) m M b| ≤ Z*K*q^j := by
  obtain ⟨K,q,kp,qp,q1,U⟩ := permanent_ordinary_hard_upper J law ar r1 br
  refine ⟨K,q,kp,qp,q1,?_⟩
  intro m hm M mp lim time j b bp T Z
  let μ := (((P.prod P).prod P).prod (permanentUniforms m))
  let F := fun z => (permanentGibbsPair J hm mp lim z).swap
  let A := ordinarySoftWall J T (2^j) (-log r)
  let V := (fun z : PermanentSample Ω m => z.1.1.1) ⁻¹' A
  let E := F ⁻¹' ordinaryEarlyComparison m m b
  have lawF : MeasurePreserving F μ (pairLaw (expTilt M mp) m) :=
    (reversal_preserves_boltz _ _).comp (permanent_pair_exact J law hm mp lim)
  have full : ordinaryFullMass m M b = μ.real E := by
    rw [ordinaryFullMass,dite_eq_left mp]
    exact (global_packet_event lawF _ MeasurableSet.of_discrete).symm
  have mA : MeasurableSet A := by
    simp only [A,ordinarySoftWall,ofPred_forall]
    exact MeasurableSet.iInter (fun _ => measurableSet_le (eval_meas J _) measurable_const)
  have mV : MeasurableSet V := mA.preimage (by fun_prop)
  have cut : ordinaryRetainedMass J (2^j) (-log r) m M b = μ.real (E ∩ V) := by
    rw [ordinaryRetainedMass,dite_eq_left (show 0 < m ∧ 0 < M ∧ (m:ℝ) ≤ M from ⟨hm,mp,lim⟩)]
    dsimp only
    rw [three_aux_wall_restriction]
    exact measureReal_restrict_apply' mV
  have miss := (U hm mp lim time).2 j
  have est : μ.real ((F ⁻¹' event m) \ V) ≤ Z*K*q^j := by
    simpa only [V,A,ordinarySoftWall,softProfile,neg_neg,preimage_ofPred_eq] using miss
  rw [full,cut,abs_of_nonneg (sub_nonneg.mpr (measureReal_mono inter_subset_left))]
  have eq := measureReal_inter_add_sdiff (μ := μ) (s := E) mV
  rw [show μ.real E - μ.real (E ∩ V) = μ.real (E \ V) by linarith only [eq]]
  exact (measureReal_mono (sdiff_subset_sdiff (preimage_mono (ordinary_early_sub bp)) Subset.rfl)).trans est

#print axioms ordinary_mass_zero
#print axioms ordinary_wall_error
end KiwiLean.R007.Gaussian
