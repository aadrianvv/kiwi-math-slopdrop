import KiwiLean.R192.StablePrimalVolume
import KiwiLean.R192.FiniteDirectionMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact

/-!
# R192 §5: finite atomic approximants for the actual direction gauge

A spanning support forces a strictly positive minimum of the
homogeneous gauge on the Euclidean unit sphere. A single Borel
quantization on the same coordinate direction sphere both approximates
the gauge uniformly and supplies the positive weights of its atomic law.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Matrix
open scoped ENNReal Topology InnerProductSpace

namespace KiwiLean.R192.SphereGaugeApproximation

open StableMatrixPositive StablePrimalVolume GaussianLaplaceMixture
open UniformDirectionIntegrals FiniteDirectionMeasure

noncomputable section

variable {n : ℕ}

abbrev Directions (n : ℕ) := UnitDirections (Fin n)

/-- The Euclidean vector with a direction's existing coordinates. -/
def directionVector (u : Directions n) : Euclidean n := WithLp.toLp 2 u.val

theorem norm_directionVector (u : Directions n) : ‖directionVector u‖ = 1 := by
  have h : ‖directionVector u‖ ^ 2 = 1 :=
    (EuclideanSpace.real_norm_sq_eq (directionVector u)).trans u.property
  nlinarith [norm_nonneg (directionVector u)]

/-- The closed body associated with a homogeneous integral gauge. -/
def sphereBody (ν : Measure (Directions n)) (p : ℝ) : Set (Euclidean n) :=
  {x | directionGauge ν p x ≤ 1}

theorem compact_directions : CompactSpace (Directions n) := by
  apply isCompact_iff_compactSpace.mp
  let c : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hc : IsCompact c := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hc.of_isClosed_subset
  · exact isClosed_eq
      (continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2))
      continuous_const
  · intro x hx i _
    exact abs_le.mp (unitDirection_bounded (⟨x, hx⟩ : Directions n) i)

private theorem continuous_kernel {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun z : Euclidean n × Directions n => |WithLp.ofLp z.1 ⬝ᵥ z.2.val| ^ p) := by
  have hc : Continuous (fun z : Euclidean n × Directions n => WithLp.ofLp z.1 ⬝ᵥ z.2.val) :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp continuous_fst).mul
        (((continuous_apply i).comp continuous_subtype_val).comp continuous_snd)
  exact hc.abs.rpow_const (fun _ => Or.inr hp)

theorem continuous_directionGauge (ν : Measure (Directions n)) [IsFiniteMeasure ν] {p : ℝ}
    (hp : 0 ≤ p) : Continuous (directionGauge ν p) := by
  let _ : CompactSpace (Directions n) := compact_directions
  have hc := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun (x : Euclidean n) (u : Directions n) => |WithLp.ofLp x ⬝ᵥ u.val| ^ p)
    (continuous_kernel hp) (isCompact_univ (X := Directions n))
  change Continuous (fun x : Euclidean n => ∫ u : Directions n, |WithLp.ofLp x ⬝ᵥ u.val| ^ p ∂ν)
  simpa only [Measure.restrict_univ] using hc

theorem directionGauge_pos_of_spans (ν : Measure (Directions n)) [IsFiniteMeasure ν] {p : ℝ}
    (hp : 0 ≤ p) (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    {x : Euclidean n} (hx : x ≠ 0) : 0 < directionGauge ν p x := by
  let _ : CompactSpace (Directions n) := compact_directions
  let k (u : Directions n) : ℝ := |WithLp.ofLp x ⬝ᵥ u.val| ^ p
  have kcont : Continuous k := (continuous_kernel hp).comp (continuous_const.prodMk continuous_id)
  have kint : Integrable k ν :=
    kcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have kpos (u : Directions n) : 0 ≤ k u := Real.rpow_nonneg (abs_nonneg _) _
  by_contra h
  have hz : directionGauge ν p x = 0 :=
    le_antisymm (not_lt.mp h) (directionGauge_nonneg ν p x)
  have kzero : ∀ᵐ u ∂ν, k u = 0 := (integral_eq_zero_iff_of_nonneg kpos kint).mp hz
  have supp := ν.support_subset_of_isClosed (isClosed_eq kcont continuous_const) kzero
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => WithLp.ofLp x ⬝ᵥ v
      map_add' := dotProduct_add (WithLp.ofLp x)
      map_smul' := fun c v => dotProduct_smul c (WithLp.ofLp x) v }
  have ker : Submodule.span ℝ (Subtype.val '' ν.support) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    apply LinearMap.mem_ker.mpr
    change WithLp.ofLp x ⬝ᵥ u.val = 0
    by_contra hn
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hn) p).ne' (supp hu)
  have inKer : WithLp.ofLp x ∈ L.ker := ker (span ▸ Submodule.mem_top)
  have eq : WithLp.ofLp x = 0 := dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp inKer)
  exact hx (by simpa using congrArg (WithLp.toLp 2) eq)

theorem sphereGauge_zero (ν : Measure (Directions n)) {p : ℝ} (hp : 0 < p) :
    directionGauge ν p (0 : Euclidean n) = 0 := by
  simp [directionGauge, Real.zero_rpow hp.ne']

/-- Each nonzero test vector is its Euclidean norm times an actual
coordinate unit direction. -/
theorem exists_direction_factor {x : Euclidean n} (hx : x ≠ 0) :
    ∃ u : Directions n, ‖x‖ • directionVector u = x := by
  let y := ‖x‖⁻¹ • x
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖y‖ = 1 := by
    rw [show y = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  let u : Directions n := ⟨WithLp.ofLp y, by
    rw [← EuclideanSpace.real_norm_sq_eq, hy, one_pow]⟩
  refine ⟨u, ?_⟩
  change ‖x‖ • (‖x‖⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- A true positive lower bound on the degree-p gauge, coming from
compactness of the test sphere rather than a concrete finite support. -/
theorem exists_sphereGauge_lower [Nonempty (Fin n)] (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    {p : ℝ} (hp : 0 < p) (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ * ‖x‖ ^ p ≤ directionGauge ν p x := by
  let _ : CompactSpace (Directions n) := compact_directions
  have hc : Continuous (fun u : Directions n => directionGauge ν p (directionVector u)) :=
    (continuous_directionGauge ν hp.le).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val)
  obtain ⟨u, -, hm⟩ := (isCompact_univ (X := Directions n)).exists_isMinOn
    Set.univ_nonempty hc.continuousOn
  let δ := directionGauge ν p (directionVector u)
  have dpos : 0 < δ := directionGauge_pos_of_spans ν hp.le span
    (fun hz => by simpa [hz] using norm_directionVector u)
  refine ⟨δ, dpos, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hp.ne', sphereGauge_zero ν hp]
  obtain ⟨v, hv⟩ := exists_direction_factor hx
  have scale : directionGauge ν p x = ‖x‖ ^ p * directionGauge ν p (directionVector v) :=
    (congrArg (directionGauge ν p) hv.symm).trans
      (directionGauge_smul ν p ‖x‖ (norm_pos_iff.mpr hx) _)
  rw [scale, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hm (Set.mem_univ v)) (Real.rpow_nonneg (norm_nonneg _) _)

/-- A single Borel map couples the original directions and all entries
of the new atomic gauge. The error estimate is global by homogeneity. -/
theorem exists_atomic_gauge_approximation [Nonempty (Fin n)]
    (ν : Measure (Directions n)) [IsFiniteMeasure ν] {p ε ρ : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (move : Directions n → Directions n) (s : Finset (Directions n)),
      Measurable move ∧ (∀ u, dist u (move u) < ρ) ∧
      (∀ u ∈ s, 0 < (ν.map move) {u} ∧ (ν.map move) {u} < ∞) ∧
      (ν.map move = ∑ u ∈ s, (ν.map move) {u} • Measure.dirac u) ∧
      ∀ x, |directionGauge (ν.map move) p x - directionGauge ν p x| ≤ ε * ‖x‖ ^ p := by
  let _ : CompactSpace (Directions n) := compact_directions
  let k (z : Directions n × Directions n) := |z.2.val ⬝ᵥ z.1.val| ^ p
  have kcont : Continuous k := by
    change Continuous (fun z : Directions n × Directions n => |z.2.val ⬝ᵥ z.1.val| ^ p)
    have hc : Continuous (fun z : Directions n × Directions n =>
        (directionVector z.2, z.1)) :=
      (((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val).comp
        continuous_snd).prodMk continuous_fst
    exact (continuous_kernel hp.le).comp hc
  obtain ⟨move, mm, finite, close, error⟩ := uniform_pushforward ν k kcont hε hρ
  obtain ⟨s, mass, measure⟩ := finite_pushforward_atoms ν mm finite
  refine ⟨move, s, mm, close, fun u hu => (mass u hu).2, measure, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hp.ne', sphereGauge_zero _ hp]
  obtain ⟨u, hu⟩ := exists_direction_factor hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have scale (m : Measure (Directions n)) : directionGauge m p x =
      ‖x‖ ^ p * directionGauge m p (directionVector u) :=
    (congrArg (directionGauge m p) hu.symm).trans (directionGauge_smul m p ‖x‖ hnorm _)
  have err : |directionGauge (ν.map move) p (directionVector u) -
      directionGauge ν p (directionVector u)| < ε := error u
  rw [scale (ν.map move), scale ν, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hnorm.le _), mul_comm ε]
  exact mul_le_mul_of_nonneg_left err.le (Real.rpow_nonneg hnorm.le _)

end
end KiwiLean.R192.SphereGaugeApproximation
