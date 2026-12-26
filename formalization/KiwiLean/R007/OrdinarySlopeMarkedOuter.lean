import KiwiLean.R007.OrdinaryPermanentOuter
import KiwiLean.R007.OrdinaryRetainedPrice
import KiwiLean.R007.OrdinaryTrueToleranceOrder

/-! Any further observations of the two arrays can be retained when
removing the soft wall. Only the lower slope of the cuts enters the
escape estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem rank_slope_in_relaxed {m : ℕ} (hm : 0 < m) {M R : ℝ} (lim : (m:ℝ) ≤ M) (rn : 0 ≤ R)
    {b : ℕ → ℝ} (slope : ∀ k ≤ m, -(R*k*sqrt M) ≤ b k) :
    ordinaryEarlyComparison m m b ⊆ relaxedGibbsCuts M m R := by
  intro v hv k kp km
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < M := by linarith
  have den : sqrt ((m:ℝ)+1) ≤ 2*sqrt M :=
    calc _ ≤ sqrt (4*M) := sqrt_le_sqrt (by linarith)
         _ = _ := by rw [sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]; norm_num
  have lo := (slope k km).trans (hv k kp km)
  calc
    _ ≤ (R*k*sqrt M)/(2*M) := div_le_div_of_nonneg_right (by linarith only [lo]) (by positivity)
    _ = R*k/(2*sqrt M) := by
      apply (div_eq_div_iff (by positivity : 2*M ≠ 0) (by positivity)).mpr
      calc _ = 2*(R*k)*(sqrt M)^2 := by ring
           _ = _ := by rw [sq_sqrt mp.le]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) den

theorem slope_marked_outer {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r : ℝ} (ar : 1/sqrt 2 < r) (r1 : r < 1) (br : packetGain < r) :
    ∃ (N : ℕ) (K q : ℝ), 0 ≤ K ∧ 0 ≤ q ∧ q < 1 ∧ ∀ {m : ℕ} (hm : 0 < m)
      {M R : ℝ} (mp : 0 < M) (lim : (m:ℝ) ≤ M), 0 ≤ R → 1 ≤ log ((m:ℝ)+1) →
      ∀ (j : ℕ) (b : ℕ → ℝ), (∀ k ≤ m, -(R*k*sqrt M) ≤ b k) → ∀ B : Set (ArrayPair m),
      let T := log ((m:ℝ)+1)
      let Z := P.real {z | ∀ i : ℚ, J (interior T (grid T i)) z ≤ 0}
      let A := ordinarySoftWall J T (2^j+R) (-log r)
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      let E := ordinaryEarlyComparison m m b ∩ B
      |(pairLaw (expTilt M mp) m).real E - Q.real (F ⁻¹' E)| ≤ Z*(1+R)^N*K*q^j := by
  obtain ⟨N,K,q,kn,qn,qu,H⟩ := permanent_slope_upper J law ar r1 br
  refine ⟨N,K,q,kn,qn,qu,?_⟩
  intro m hm M R mp lim rn time j b slope B T Z A Q F E
  let μ := (((P.prod P).prod P).prod (permanentUniforms m))
  let V := (fun z : PermanentSample Ω m => z.1.1.1) ⁻¹' A
  have lawF : MeasurePreserving F μ (pairLaw (expTilt M mp) m) :=
    (reversal_preserves_boltz _ _).comp (permanent_pair_exact J law hm mp lim)
  have mA : MeasurableSet A := by
    simp only [A,ordinarySoftWall,ofPred_forall]
    exact MeasurableSet.iInter (fun _ => measurableSet_le (eval_meas J _) measurable_const)
  have mV : MeasurableSet V := mA.preimage (by fun_prop)
  have est : μ.real ((F ⁻¹' relaxedGibbsCuts M m R) \ V) ≤ Z*(1+R)^N*K*q^j := by
    simpa only [V,A,ordinarySoftWall,softProfile,neg_neg,preimage_ofPred_eq] using
      (H hm mp lim rn time).2 j
  have sub : E ⊆ relaxedGibbsCuts M m R :=
    inter_subset_left.trans (rank_slope_in_relaxed hm lim rn slope)
  have cut : Q.real (F ⁻¹' E) = μ.real ((F ⁻¹' E) ∩ V) := by
    unfold Q
    rw [three_aux_wall_restriction]
    exact measureReal_restrict_apply' mV
  rw [← global_packet_event lawF E MeasurableSet.of_discrete,cut,
    abs_of_nonneg (sub_nonneg.mpr (measureReal_mono inter_subset_left))]
  have eq := measureReal_inter_add_sdiff (μ := μ) (s := F ⁻¹' E) mV
  rw [show μ.real (F ⁻¹' E) - μ.real ((F ⁻¹' E) ∩ V) = μ.real ((F ⁻¹' E) \ V)
    by linarith only [eq]]
  exact (measureReal_mono (sdiff_subset_sdiff (preimage_mono sub) Subset.rfl)).trans est

#print axioms slope_marked_outer
end KiwiLean.R007.Gaussian
