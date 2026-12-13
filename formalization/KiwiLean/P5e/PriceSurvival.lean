import KiwiLean.P5e.PriceSphere
import KiwiLean.P5e.ConePricePower
import KiwiLean.P5e.ConeEuclidean
import KiwiLean.P5e.RestartDEnvelope

/-! A purely deterministic sufficient geometric hypothesis for sharp
cone survival. An actual identification of the spherical principal
eigenfunction is not part of this reduction. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory ProbabilityTheory Set Metric KiwiLean.P5d RestartD KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ} {K : Set (Space d)} {f : Space d → ℝ} {v : Space d} {p : ℝ}

/-- The normalization, boundary condition and spherical mean-value
property of the positive homogeneous price. -/
structure HarmonicPrice (K : Set (Space d)) (v : Space d) (p : ℝ) (f : Space d → ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ z, 0 ≤ f z
  positive : ∀ z, z ∉ K ↔ 0 < f z
  normalized : f (-v) = 1
  homogeneous : ∀ r : ℝ, 0 < r → ∀ z, f (r • z) = r^p*f z
  mean : SphereMean K f

abbrev alive (K : Set (Space d)) (v : Space d) := survives (toEuclidean d) v K
abbrev weightedLaw (K : Set (Space d)) (v : Space d) :=
  killed (Law (standard d)) (project (toEuclidean d)) v (alive K v)

theorem HarmonicPrice.conserved_closed [Nonempty (Fin d)] (h : HarmonicPrice K v p f)
    (hk : IsClosed K) (hsm : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K) (hp : p ≤ 1) {t : ℝ} (ht : 0 < t) :
    t^(p/2)*(∫ z, f z ∂weightedLaw K v t) = 1 := by
  let S := (1 : Matrix (Fin d) (Fin d) ℝ)
  exact price_at (toEuclidean d) v (wiener_spec S) hk h.cont h.nonneg h.positive
    (h.mean.local h.cont)
    (path_envelope (stream_iid S) (wiener_spec S) _ h.cont hp h.homogeneous)
    hsm h.homogeneous h.normalized ht

theorem standard_bounds_closed (hk : IsClosed K) (hsm : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K) (v : Space d) :
    ∃ D : ℝ, KernelBounds K volume (weightedLaw K v) D := by
  have h := standardLaw v hk
  let : ∀ t, IsFiniteMeasure (weightedLaw K v t) := fun _ ↦ by
    unfold weightedLaw killed; infer_instance
  have hout (t : ℝ) (ht : 1 ≤ t) :
      (weightedLaw K v t).real Kᶜ = (weightedLaw K v t).real univ := by
    have hu := zero_lt_one.trans_le ht
    have hm := hk.measurableSet.compl
    have hs : alive K v t ⊆ endpoint (project (toEuclidean d)) v t ⁻¹' Kᶜ := by
      intro ω hw hw'
      have hx := hsm (Real.sqrt t) (by positivity)
        (endpoint (project (toEuclidean d)) v t ω) hw'
      rw [endpoint,smul_inv_smul₀ (by positivity)] at hx
      exact h.outside t hu ω hw hx
    unfold weightedLaw alive
    rw [h.mass hu,killed,map_measureReal_apply (h.end_meas hu) hm,
      measureReal_restrict_apply (hm.preimage (h.end_meas hu)),inter_eq_self_of_subset_right hs]
  obtain ⟨A,hA,hA'⟩ := last_density (Fin d)
  refine kernelBounds_of_free v IsGaussian.integrable_id integral_id_stdGaussian ?_
    hA hA' hout (fun _ ht ↦ h.free ht) (fun _ ht ↦ h.step ht)
  exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
    IsGaussian.memLp_two_id

theorem HarmonicPrice.exit_power_closed [Nonempty (Fin d)] (h : HarmonicPrice K v p f)
    (hk : IsClosed K) (hsm : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K, a • x ∈ K) (hp : 0 < p) (hp' : p ≤ 1) :
    ExitPower p (fun t ↦ (Law (standard d)).real (alive K v t)) := by
  let : ∀ t, IsFiniteMeasure (weightedLaw K v t) := fun _ ↦ by
    unfold weightedLaw killed; infer_instance
  obtain ⟨D,hD⟩ := standard_bounds_closed hk hsm v
  obtain ⟨A,hA,hl⟩ := linear_growth h.cont hp' h.homogeneous
  have hh (t : ℝ) (ht : 1 ≤ t) := h.conserved_closed hk hsm hp' (zero_lt_one.trans_le ht)
  have hi (t : ℝ) (ht : 1 ≤ t) : Integrable f (weightedLaw K v t) := by
    by_contra hn
    have he := hh t ht
    rw [integral_undef hn,mul_zero] at he
    exact zero_ne_one he
  obtain ⟨c,hc,C,hC,hb⟩ := hD.of_price hk hp (by linarith) h.cont h.nonneg
    (fun z hz ↦ (h.positive z).mp hz) hA (fun z ↦ (le_abs_self _).trans (hl z)) hi hh
  refine ⟨c,hc,C,hC,fun t ht ↦ ?_⟩
  have hm := (standardLaw v hk).mass (zero_lt_one.trans_le ht)
  have hu := hb t ht
  dsimp only [weightedLaw,alive] at hu
  rw [hm] at hu
  exact hu

theorem standard_bounds (hk : Pointed K) (v : Space d) :
    ∃ D : ℝ, KernelBounds K volume (weightedLaw K v) D :=
  standard_bounds_closed hk.closed hk.smul v

theorem HarmonicPrice.exit_power [Nonempty (Fin d)] (h : HarmonicPrice K v p f)
    (hk : Pointed K) (hp : 0 < p) (hp' : p ≤ 1) :
    ExitPower p (fun t ↦ (Law (standard d)).real (alive K v t)) :=
  h.exit_power_closed hk.closed hk.smul hp hp'

theorem HarmonicPrice.spectral_corridor {lam : ℝ} (hd : 2 ≤ d) (hk : Pointed K)
    (hv : v ∈ interior K) (hn : v ≠ 0) (hl : 0 < lam) (hu : lam ≤ (d:ℝ)-1)
    (h : HarmonicPrice K v (spectralDegree d lam) f) (C₀ : ℝ) (hC : 0 ≤ C₀) :
    Nonempty (Corridor K v (spectralDegree d lam) C₀ (weightedLaw K v)) := by
  let : ∀ t, IsFiniteMeasure (weightedLaw K v t) := fun _ ↦ by
    unfold weightedLaw killed; infer_instance
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  obtain ⟨hp,hp'⟩ := spectral_range hd hl hu
  obtain ⟨D,hD⟩ := standard_bounds hk v
  refine hD.corridor hk (by simpa [Space] using hd) hv hn hp (by linarith) ?_ C₀ hC
  obtain ⟨c,hc,C,hC',hb⟩ := h.exit_power hk hp hp'
  refine ⟨c,hc,C,hC',fun t ht ↦ ?_⟩
  dsimp only [weightedLaw,alive]
  rw [(standardLaw v hk.closed).mass (zero_lt_one.trans_le ht)]
  exact hb t ht

#print axioms HarmonicPrice.exit_power
#print axioms HarmonicPrice.spectral_corridor
end
end KiwiLean.P5e.Cone.Mesh
