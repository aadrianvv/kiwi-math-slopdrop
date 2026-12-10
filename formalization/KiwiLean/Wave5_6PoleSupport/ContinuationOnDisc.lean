import KiwiLean.Wave5_6PoleSupport.ActualClusterPole
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped ENNReal NNReal Topology
open Filter FormalMultilinearSeries
open KiwiLean.Wave5_6.General KiwiLean.Wave5_6.Criterion
namespace KiwiLean.Wave5_6

/-- A normal-form meromorphic continuation of the Taylor germ agrees
throughout the Taylor disc. This uses the meromorphic identity theorem
on the connected disc, and not an extra pointwise equality assumption. -/
theorem continuation_eq_on_taylor_disc (q : FormalMultilinearSeries ℂ ℂ ℂ)
    (hR : 0 < q.radius) (F : ℂ → ℂ) (hF : ∀ z, MeromorphicNFAt F z)
    (hGerm : F =ᶠ[𝓝 0] q.sum) :
    ∀ z, ‖z‖ₑ < q.radius → F z = q.sum z := by
  let U := Metric.eball (0:ℂ) q.radius
  let H := F-q.sum
  have Hanalytic : AnalyticOnNhd ℂ q.sum U := q.analyticOnNhd
  have HM : MeromorphicOn H U := fun z hz => (hF z).meromorphicAt.sub
    (Hanalytic z hz).meromorphicAt
  have h0 : (0:ℂ) ∈ U := by
    change (0:ℂ) ∈ Metric.eball (0:ℂ) q.radius
    simpa [Metric.mem_eball] using hR
  have ho : meromorphicOrderAt H 0 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hGerm.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr hz
  intro z hz
  have hzU : z ∈ U := by
    change z ∈ Metric.eball (0:ℂ) q.radius
    exact mem_eball_zero_iff.mpr hz
  have ht := HM.meromorphicOrderAt_eq_top_of_isPreconnected Metric.isPreconnected_eball h0 hzU ho
  have HE : F =ᶠ[𝓝[≠] z] q.sum := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht] with x hx
    exact sub_eq_zero.mp hx
  have HE' := ((hF z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (Hanalytic z hzU).meromorphicNFAt).mp HE
  exact Filter.EventuallyEq.eq_of_nhds HE'

noncomputable def canonicalPhase (d : ℕ) : ℂ :=
  Complex.exp ((Real.pi:ℂ)*Complex.I/(d:ℂ))

theorem canonicalPhase_pow (d : ℕ) (hd : 0<d) :
    canonicalPhase d ^ d = -1 := by
  unfold canonicalPhase
  rw [← Complex.exp_nat_mul]
  have Hd : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  rw [show (d:ℂ)*((Real.pi:ℂ)*Complex.I/(d:ℂ))=(Real.pi:ℂ)*Complex.I by field_simp [Hd],
    Complex.exp_pi_mul_I]

/-- Wave 5.6's boundary-pole conclusion for every certified odd-multiple
gap family, relative only to a meromorphic normal-form continuation
of the actual reciprocal Taylor germ (the continuation input is
Ehrenborg's). -/
theorem actual_pole_from_meromorphic_germ {m : ℕ} (σ : Perm m) [NeZero m]
    (d : ℕ) (hd : 0<d)
    (rule : ∀ s, 0<s → s<m → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1)
    (period : ℕ) (hper : 0<period)
    (growth : ∀ l > 0, (period*l+1).factorial ≤
      period^(period*l+1)*Fintype.card (PrefixWord (σ:=σ) (period*l+1)))
    (F : ℂ → ℂ) (hF : ∀ z, MeromorphicNFAt F z)
    (hGerm : F =ᶠ[𝓝 0] (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).sum) :
    ∃ R : ℝ≥0, 0 < R ∧ R ≤ period ∧
      (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius = R ∧
      meromorphicOrderAt F (canonicalPhase d*((R:ℝ):ℂ)) < 0 := by
  let q := complexSeries ((avoidanceEGF (σ:=σ))⁻¹)
  have h0 : 0 < q.radius := (by norm_num : (0:ℝ≥0∞)<((1/2:ℝ≥0):ℝ≥0∞)).trans_le
    (radius_half_of_coeff_bound _ (reciprocal_coeff_abs_upper (σ:=σ)))
  exact actual_cluster_pole_of_meromorphic_extension σ d hd rule period hper growth
    (canonicalPhase d) (canonicalPhase_pow d hd) F (fun z => (hF z).meromorphicAt)
    (continuation_eq_on_taylor_disc q h0 F hF hGerm)

#print axioms actual_pole_from_meromorphic_germ
end KiwiLean.Wave5_6
