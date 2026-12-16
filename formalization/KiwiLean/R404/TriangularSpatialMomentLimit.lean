import KiwiLean.R404.TriangularCutoffDensityDomination
import KiwiLean.R404.TriangularMultipointCutoffLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! R404 PROOF §3, (6) to (5): integrate the literal Euclidean cutoff
probabilities. The common pointwise limit is used only at distinct
interior tuples. Outside the disk, rounded cutoff probabilities are
eventually zero; both discarded boundary sets are proved null. The
ordinary one-arm input gives a checked integrable envelope. -/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal NNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

def spatialInterior {m : ℕ} (K : ℝ) (y : Fin m → ℝ×ℝ) : Prop :=
  Injective (Fin.cons (0:ℝ×ℝ) y) ∧ ∀ i, ‖equilateralCoordinates (y i)‖ < K

theorem eventually_cutoffDensity_zero_of_outside {m : ℕ} (p : ℝ → Set.Icc (0:ℝ) 1)
    {K : ℝ} {y : Fin m → ℝ×ℝ} {i : Fin m} (h : K < ‖equilateralCoordinates (y i)‖) :
    ∀ᶠ R : ℝ in atTop, euclideanCutoffDensity (p R) R K m y = 0 := by
  have H := (tendsto_scaledEquilateral_floor (y i)).norm
  filter_upwards [eventually_gt_atTop (0:ℝ),H.eventually (Ioi_mem_nhds h)] with R hR hOut
  have hFar : K*R ≤ euclideanRadius (latticeFloorSite R (y i)) := by
    apply (mem_locatedExterior_origin_iff hR _).mp
    change K ≤ dist (scaledEquilateral R (latticeFloorSite R (y i))) 0
    rw [dist_zero_right]
    exact (show K < ‖scaledEquilateral R (latticeFloorSite R (y i))‖ from hOut).le
  have hEmpty : euclideanJointCutoff R K (Fin.cons 0 (fun j => latticeFloorSite R (y j))) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    exact hω.2 ⟨latticeFloorSite R (y i),by simpa using hω.1 i.succ,hFar⟩
  rw [euclideanCutoffDensity_eq_floor (p R) hR,scaledCutoffMass,hEmpty,measureReal_empty,mul_zero]

/-- The spatial handoff itself: exact common pointwise limits at the
actual rounded interior tuples imply a common limit of (5). -/
theorem euclideanCutoffMoment_tendsto_of_pointwise_eq6 {σ : Type*}
    (p : σ → ℝ → Set.Icc (0:ℝ) 1) {K A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 0 < m)
    (hArm : ∀ j, ∀ᶠ R : ℝ in atTop,
      ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
        (siteLaw (p j R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent))
    (hPoint : ∀ y : Fin m → ℝ×ℝ, spatialInterior K y → ∃ l : ℝ, ∀ j,
      Tendsto (fun R : ℝ => scaledCutoffMass (p j R) R K (Fin.cons 0
        (fun i => latticeFloorSite R (y i)))) atTop (𝓝 l)) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ => euclideanCutoffMoment (p j R) R K m) atTop (𝓝 L) := by
  let B : ℕ := ⌈euclideanCutoffBoxScale K+1⌉₊
  let f (y : Fin m → ℝ×ℝ) : ℝ :=
    if h : spatialInterior K y then (hPoint y h).choose else 0
  have hB : euclideanCutoffBoxScale K+1 ≤ (B:ℝ) := Nat.le_ceil _
  have hF (y : Fin m → ℝ×ℝ) (h : spatialInterior K y) : f y = (hPoint y h).choose :=
    dite_eq_left h
  have hLim (j : σ) : ∀ᵐ y : Fin m → ℝ×ℝ ∂volume,
      Tendsto (fun R : ℝ => euclideanCutoffDensity (p j R) R K m y) atTop (𝓝 (f y)) := by
    filter_upwards [ae_anchoredCoordinates_injective m,ae_tuple_equilateralNorm_ne K m] with y hi hn
    by_cases h : spatialInterior K y
    · rw [hF y h]
      refine ((hPoint y h).choose_spec j).congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      exact (euclideanCutoffDensity_eq_floor (p j R) hR K m y).symm
    · have hnot : ¬ ∀ i, ‖equilateralCoordinates (y i)‖ < K := fun h' => h ⟨hi,h'⟩
      obtain ⟨i,hi'⟩ := not_forall.mp hnot
      have hGreater : K < ‖equilateralCoordinates (y i)‖ :=
        lt_of_le_of_ne (le_of_not_gt hi') (Ne.symm (hn i))
      rw [show f y = 0 by exact dite_eq_right h]
      exact tendsto_const_nhds.congr' ((eventually_cutoffDensity_zero_of_outside (p j) hGreater).mono
        fun _ hR => hR.symm)
  refine ⟨∫ y, f y,?_⟩
  intro j
  have hMeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (euclideanCutoffDensity (p j R) R K m) volume :=
    Eventually.of_forall fun R => (measurable_euclideanCutoffDensity (p j R) R K m).aestronglyMeasurable
  have hDom : ∀ᶠ R : ℝ in atTop, ∀ᵐ y : Fin m → ℝ×ℝ ∂volume,
      ‖euclideanCutoffDensity (p j R) R K m y‖ ≤
        continuumNeighborMajorant B (euclideanCutoffMajorantConst A) y := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hArm j] with R hR h
    filter_upwards [ae_anchoredCoordinates_injective m] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (euclideanCutoffDensity_nonneg (p j R) (by linarith only [hR]) K m y)]
    exact euclideanCutoffDensity_le_majorant (p j R) hR hm hB hA h hy
  refine (tendsto_integral_filter_of_dominated_convergence _ hMeas hDom
    (integrable_continuumNeighborMajorant B (euclideanCutoffMajorantConst A)) (hLim j)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact integral_euclideanCutoffDensity (p j R) hR K hm

structure NearCriticalSpatialPath (lam : ℝ) where
  p : ℝ → Set.Icc (0:ℝ) 1
  parameter : ℝ → ℝ
  parameter_limit : Tendsto parameter atTop (𝓝 lam)
  parameter_eq : ∀ᶠ R in atTop, (p R:ℝ) = 1/2+parameter R*R^(-(3/4:ℝ))

def spatialPhysicalMarks {m : ℕ} (y : Fin m → ℝ×ℝ) (i : Fin (m+1)) : PhysicalPlane :=
  equilateralCoordinates (Fin.cons (α := fun _ => ℝ×ℝ) 0 y i)

def NearCriticalSpatialPath.rounded {lam : ℝ} (P : NearCriticalSpatialPath lam)
    {m : ℕ} (y : Fin m → ℝ×ℝ) : NearCriticalMultipointPath (spatialPhysicalMarks y) 0 lam where
  p := P.p
  points R := Fin.cons 0 (fun i => latticeFloorSite R (y i))
  anchored R := Fin.cons_zero _ _
  boundedRounding := by
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := dist_scaledEquilateral_floor_le hR (0:ℝ×ℝ)
      simpa only [spatialPhysicalMarks,Fin.cons_zero,latticeFloorSite_zero] using h
    · simpa only [spatialPhysicalMarks,Fin.cons_succ] using dist_scaledEquilateral_floor_le hR (y j)
  parameter := P.parameter
  parameter_limit := P.parameter_limit
  parameter_eq := P.parameter_eq

/-- Only the explicit prior/coupling inputs to Eq. (6) are required
at each distinct interior tuple. The normalization, bounded lattice
rounding, null sets and dominated convergence are discharged here. -/
def SpatialEq6Inputs {σ : Type*} {lam : ℝ} (P : σ → NearCriticalSpatialPath lam)
    {m : ℕ} (K : ℝ) (y : Fin m → ℝ×ℝ) : Prop :=
  ∃ (b c C : ℝ) (q Karm : ℝ≥0), 0 < b ∧ 0 < c ∧ 0 ≤ C ∧
    Pairwise (fun i j => 4*b < dist (spatialPhysicalMarks y i) (spatialPhysicalMarks y j)) ∧
    (∀ i, dist (spatialPhysicalMarks y i) 0 + b < K) ∧ 0 < q ∧ q < 1 ∧ 1 ≤ Karm ∧
    LocatedMicroscopicArmBound (fun j => (P j).rounded y) b c C ∧
    MultipointOrdinaryInputs (fun j => (P j).rounded y) b q Karm ∧
    MultipointMacroDiskLimits (fun j => (P j).rounded y) K

theorem nearCritical_spatialMoment_eq5 {σ : Type*} [Nonempty σ] {lam : ℝ}
    (P : σ → NearCriticalSpatialPath lam) {K A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 0 < m)
    (hArm : ∀ j, ∀ᶠ R : ℝ in atTop,
      ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
        (siteLaw ((P j).p R)).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent))
    (hJoint : ∀ y : Fin m → ℝ×ℝ, spatialInterior K y → SpatialEq6Inputs P K y) :
    ∃ L : ℝ, ∀ j, Tendsto (fun R : ℝ => euclideanCutoffMoment ((P j).p R) R K m) atTop (𝓝 L) := by
  let _ : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply euclideanCutoffMoment_tendsto_of_pointwise_eq6 (fun j => (P j).p) hA hm hArm
  intro y hy
  obtain ⟨b,c,C,q,Karm,hb,hc,hC,hSep,hFar,hq,hq₁,hKA,hmicro,hOrd,hMacro⟩ := hJoint y hy
  have hz0 : spatialPhysicalMarks y 0 = 0 := by
    simp only [spatialPhysicalMarks,Fin.cons_zero,equilateralCoordinates_zero]
  exact nearCritical_multipoint_cutoff_eq6 (fun j => (P j).rounded y) hb hc hC hz0
    hSep hFar hq hq₁ hKA hmicro hOrd hMacro

#print axioms euclideanCutoffMoment_tendsto_of_pointwise_eq6
#print axioms nearCritical_spatialMoment_eq5

end KiwiLean.R404.Triangular

