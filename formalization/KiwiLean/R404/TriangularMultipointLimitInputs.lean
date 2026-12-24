import KiwiLean.R404.TriangularMultipointArmCoupling
import KiwiLean.R404.TriangularMultipointNormalizer

/-! R404 §3 inputs at their literal equilateral triangular-lattice
events and exact varying near-critical parameters. In particular
the good-scale joint-event convergence is stated separately: these
are the macroscopic SHORTCUTS and GPS inputs, not a local limit
assumption about the cluster. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

namespace KiwiLean.R404.Triangular

structure NearCriticalMultipointPath {ι : Type*} (z : ι → PhysicalPlane) (o : ι) (lam : ℝ) where
  p : ℝ → Set.Icc (0 : ℝ) 1
  points : ℝ → ι → Site
  anchored : ∀ R, points R o = 0
  boundedRounding : ∃ C ≥ 0, ∀ᶠ R in atTop, ∀ i, dist (scaledEquilateral R (points R i)) (z i) ≤ C/R
  parameter : ℝ → ℝ
  parameter_limit : Tendsto parameter atTop (𝓝 lam)
  parameter_eq : ∀ᶠ R in atTop, (p R : ℝ) = 1/2 + parameter R * R^(-(3/4 : ℝ))

theorem NearCriticalMultipointPath.rounding_eventually {ι : Type*} {z : ι → PhysicalPlane}
    {o : ι} {lam : ℝ} (f : NearCriticalMultipointPath z o lam) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, ∀ i, dist (scaledEquilateral R (f.points R i)) (z i) ≤ η := by
  obtain ⟨C,_,hC⟩ := f.boundedRounding
  have ht : Tendsto (fun R : ℝ => C/R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).const_mul C
  have ht' := (Metric.tendsto_nhds.mp ht) η hη
  filter_upwards [hC,ht'] with R hR hdist i
  exact (hR i).trans ((le_abs_self _).trans (by simpa only [Real.dist_eq,sub_zero] using hdist.le))

/-- The relocated microscopic relative error of (4), with its
vanishing fixed-b remainder absorbed in the constant. -/
def LocatedMicroscopicArmBound {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam) (b₀ c C : ℝ) : Prop :=
  ∀ j b, 0 < b → b < b₀ → ∀ᶠ R in atTop, ∀ i,
    |relativeLocatedArmMass ((f j).p R) R b c ((f j).points R i) (z i)-1| ≤ C * b^(3/4 : ℝ)

/-- The only ordinary bounds used in the two finite-scale
replacements: a literal annular circuit bound and a fixed-factor
ratio of literal arm probabilities. -/
structure MultipointOrdinaryInputs {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam) (b₀ : ℝ) (q Karm : ℝ≥0) : Prop where
  circuit : ∀ j b, 0 < b → b < b₀ → ∀ᶠ R in atTop, ∀ (i : ι) (t : ℕ),
    20 ≤ t → (t : ℝ) ≤ b*R/8 → (q : ℝ≥0∞) ≤ siteLaw ((f j).p R) (openSurroundingCircuit ((f j).points R i) t)
  armRatio : ∀ j b δ ν, (0 : ℝ) < ν → 136*ν ≤ δ → 200*δ ≤ b → b < b₀ →
    ∀ᶠ R in atTop, ∀ (i : ι) (k : ℕ), k < insideOutBlockCount ν δ →
    siteLaw ((f j).p R) {ω | OpenBetween ω (boxAround ((f j).points R i) (8*insideOutHistoryScale R ν k+2))
      (locatedExterior R (z i) b)} ≤
      (Karm : ℝ≥0∞) * siteLaw ((f j).p R) (locatedDiskArm R (z i) ((insideOutHistoryScale R ν k : ℝ)/(4*R)) b)

/-- Good fixed radii for the finite collection of literal tests.
No microscopic source or scaled cluster probability appears. -/
def GoodMultipointDiskRadii {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam) (Kcut b δ ν : ℝ) : Prop :=
  ∃ α β : ℝ, 0 < β ∧ ∀ j,
    Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real
      (jointLocatedDiskArms R ν b z ∩ euclideanProxyEvent R δ Kcut z o)) atTop (𝓝 α) ∧
    Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real (jointLocatedDiskArms R ν b z)) atTop (𝓝 β)

/-- The exact currently unproved SHORTCUTS/GPS interface: cofinally
many good b, then cofinally many good δ for each such b, then
cofinally many good ν. The two fixed-test limits must depend only
on the common limiting parameter and mark/scales, not the path. -/
def MultipointMacroDiskLimits {ι σ : Type*} {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    (f : σ → NearCriticalMultipointPath z o lam) (Kcut : ℝ) : Prop :=
  ∀ B > 0, ∃ b ∈ Ioo (0 : ℝ) B, ∀ D > 0, ∃ δ ∈ Ioo (0 : ℝ) D,
    ∀ N > 0, ∃ ν ∈ Ioo (0 : ℝ) N, GoodMultipointDiskRadii f Kcut b δ ν

theorem GoodMultipointDiskRadii.conditional_limit {ι σ : Type*} [Fintype ι]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ}
    {f : σ → NearCriticalMultipointPath z o lam} {Kcut b δ ν : ℝ}
    (good : GoodMultipointDiskRadii f Kcut b δ ν) :
    ∃ a : ℝ, ∀ j, Tendsto (fun R : ℝ =>
      ((siteLaw ((f j).p R))[|jointLocatedDiskArms R ν b z]).real (euclideanProxyEvent R δ Kcut z o))
      atTop (𝓝 a) := by
  obtain ⟨u,v,hv,h⟩ := good
  refine ⟨u/v,fun j => ?_⟩
  have hh := (h j).1.div (h j).2 hv.ne'
  convert hh using 1
  funext R
  let μ := siteLaw ((f j).p R)
  let E := jointLocatedDiskArms R ν b z
  let P := euclideanProxyEvent R δ Kcut z o
  have hm : MeasurableSet E := MeasurableSet.iInter (fun _ => measurableSet_openBetween _ _)
  change (μ[|E]).real P = μ.real (E ∩ P)/μ.real E
  simp only [measureReal_def,cond_apply hm,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]

/-- At each fixed small b the rounded sites lie within b of their
centers, the independent enlarged support disks are disjoint, and the
cutoff cluster event implies every point-arm test. -/
theorem eventual_multipoint_arm_geometry {ι : Type*} [Nontrivial ι] {z : ι → PhysicalPlane}
    {o : ι} {lam : ℝ} (f : NearCriticalMultipointPath z o lam) {η b b₀ : ℝ}
    (hη : 0 < η) (hηb : η < b) (hb : b < b₀)
    (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j)) :
    ∀ᶠ R in atTop, 0 < R ∧
      (∀ i, dist (scaledEquilateral R (f.points R i)) (z i) ≤ η) ∧
      (Pairwise fun i j => (b+R⁻¹)+(b+R⁻¹) < dist (z i) (z j)) ∧
      ∀ i, ∃ j, f.points R j ∈ locatedExterior R (z i) b := by
  have hb₀ : 0 < b₀ := hη.trans (hηb.trans hb)
  have ht := Metric.tendsto_nhds.mp
    (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)) b₀ hb₀
  filter_upwards [eventually_gt_atTop (0 : ℝ),f.rounding_eventually hη,ht] with R hR hLocate hInv
  have hInv' : R⁻¹ < b₀ := (le_abs_self _).trans_lt (by simpa only [Real.dist_eq,sub_zero] using hInv)
  refine ⟨hR,hLocate,?_,?_⟩
  · intro i j hij
    exact (show (b+R⁻¹)+(b+R⁻¹) ≤ 4*b₀ by linarith only [hb,hInv']).trans_lt (hSep hij)
  · intro i
    obtain ⟨j,hji⟩ := exists_ne i
    refine ⟨j,?_⟩
    change b ≤ dist (scaledEquilateral R (f.points R j)) (z i)
    have h := dist_triangle (z j) (scaledEquilateral R (f.points R j)) (z i)
    rw [dist_comm (z j) (scaledEquilateral R (f.points R j))] at h
    linarith only [h,hSep hji,hLocate j,hηb,hb,hb₀]

/-- Uniform in the family, and independent of the later choice of
a small b used to approximate the normalization. The proof uses
a single fixed-scale collection of genuinely independent local arms. -/
theorem exists_eventually_bounded_scaledCutoff {ι σ : Type*} [Fintype ι] [Nontrivial ι]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {Kcut b₀ c C : ℝ} (hb₀ : 0 < b₀) (hc : 0 < c) (hC : 0 ≤ C)
    (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (microscopic : LocatedMicroscopicArmBound f b₀ c C) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, ∀ᶠ R in atTop, scaledCutoffMass ((f j).p R) R Kcut ((f j).points R) ≤ M := by
  let b := b₀/2
  have hb : 0 < b := half_pos hb₀
  have hbsmall : b < b₀ := by dsimp [b]; linarith only [hb₀]
  let e := C*b^(3/4 : ℝ)
  let m := criticalArmNormalizer (Fintype.card ι) c b
  have hm : 0 < m := pow_pos (div_pos hc (Real.rpow_pos_of_pos hb _)) _
  have he : 0 ≤ e := mul_nonneg hC (Real.rpow_nonneg hb.le _)
  refine ⟨m*(1+e)^Fintype.card ι,mul_pos hm (pow_pos (by linarith only [he]) _),?_⟩
  intro j
  filter_upwards [eventual_multipoint_arm_geometry (f j) (half_pos hb)
    (half_lt_self hb) hbsmall hSep,microscopic j b hb hbsmall] with R ⟨hR,hx,hDis,hFar⟩ hMic
  let p := (f j).p R
  let x := (f j).points R
  have hs : euclideanJointCutoff R Kcut x ⊆ jointLocatedPointArms R x z b :=
    euclideanJointCutoff_subset_jointLocatedPointArms hFar
  have hNr : disjointArmNormalizer p R b x z = m * ∏ i, relativeLocatedArmMass p R b c (x i) (z i) :=
    disjointArmNormalizer_eq_product p hR hb hc x z (fun i => (hx i).trans_lt (half_lt_self hb)) hDis
  calc
    _ ≤ disjointArmNormalizer p R b x z :=
      mul_le_mul_of_nonneg_left (measureReal_mono hs) (Real.rpow_nonneg hR.le _)
    _ = _ := hNr
    _ ≤ m * ∏ _i : ι, (1+e) := by
      apply mul_le_mul_of_nonneg_left _ hm.le
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hb.le hR.le) _) measureReal_nonneg) hc.le
      · intro i _
        have hh := (abs_le.mp (hMic i)).2
        exact (sub_le_iff_le_add.mp hh).trans (by rw [add_comm])
    _ = _ := by simp

#print axioms GoodMultipointDiskRadii.conditional_limit
#print axioms eventual_multipoint_arm_geometry
#print axioms exists_eventually_bounded_scaledCutoff

end KiwiLean.R404.Triangular
