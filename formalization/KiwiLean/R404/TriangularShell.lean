import KiwiLean.R404.TriangularModel

/-! R404: finite shell truncation and actual triangular shell estimates.
The envelope inputs and moments remain explicit. Domination by the
truncated statistic and square/lattice measurability follow from the
definitions of the underlying cluster; they are not added as premises. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Real ProbabilityTheory Classical

namespace KiwiLean.R404.Triangular

theorem finite_latticeBox (r : ℝ) : (latticeBox r).Finite := by
  let n := ⌈r⌉₊
  let T : Set ℤ := Icc (-(n : ℤ)) n
  have ht : T.Finite := finite_Icc _ _
  refine (ht.prod ht).subset ?_
  intro x hx
  have hn : (siteRadius x : ℝ) ≤ n := (show (siteRadius x : ℝ) ≤ r from hx).trans (Nat.le_ceil r)
  have hn' : siteRadius x ≤ n := by exact_mod_cast hn
  have hh := max_le_iff.mp hn'
  refine ⟨?_, ?_⟩
  · change -(n : ℤ) ≤ x.1 ∧ x.1 ≤ n
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh.1
  · change -(n : ℤ) ≤ x.2 ∧ x.2 ≤ n
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh.2

theorem originCluster_subset_box_of_radius_le {r : ℝ} (hr : 0 ≤ r) {ω : Config}
    (h : clusterRadius ω ≤ ENNReal.ofReal r) : originCluster ω ⊆ latticeBox r := by
  intro x hx
  have hu := (siteRadius_le_clusterRadius hx).trans h
  change (siteRadius x : ℝ) ≤ r
  rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hr] at hu

/-- Finite volume and finite lattice radius are equivalent because bounded
subsets of the lattice are finite. -/
theorem finite_radius_iff_finite_volume (ω : Config) :
    clusterRadius ω ≠ ⊤ ↔ clusterVolume ω ≠ ⊤ := by
  constructor
  · intro hn
    have hu : clusterRadius ω ≤ ENNReal.ofReal (clusterRadius ω).toReal := by
      rw [ENNReal.ofReal_toReal hn]
    exact Set.encard_ne_top_iff.mpr ((finite_latticeBox _).subset
      (originCluster_subset_box_of_radius_le ENNReal.toReal_nonneg hu))
  · intro hv
    let C := (Set.encard_ne_top_iff.mp hv).toFinset
    have hC : ∀ x ∈ originCluster ω, x ∈ C := by
      intro x hx
      exact (Set.encard_ne_top_iff.mp hv).mem_toFinset.mpr hx
    have h : clusterRadius ω ≤ ((C.sup siteRadius : ℕ) : ℝ≥0∞) := by
      unfold clusterRadius
      apply iSup_le
      intro x
      by_cases hx : x ∈ originCluster ω
      · simp only [hx, ite_true]
        exact_mod_cast (Finset.le_sup (f := siteRadius) (hC x hx))
      · simp [hx]
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h

theorem volume_le_one_of_radius_lt_one {ω : Config} (h : clusterRadius ω < 1) :
    clusterVolume ω ≤ 1 := by
  unfold clusterVolume
  have hs : originCluster ω ⊆ {(0 : Site)} := by
    intro x hx
    have he := (siteRadius_le_clusterRadius hx).trans_lt h
    have hn : siteRadius x < 1 := by exact_mod_cast he
    have h₀ : siteRadius x = 0 := by omega
    have hxy := max_le_iff.mp h₀.le
    change x = 0
    exact Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hxy.1))
      (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hxy.2))
  exact (Set.encard_mono hs).trans_eq (Set.encard_singleton _)

/-- Whole-plane origin connectivity with the count restricted to a box;
this is not the size of the cluster grown in that box. -/
def truncatedVolume (r : ℝ) (ω : Config) : ℝ :=
  ((originCluster ω ∩ latticeBox r).encard.toNat : ℝ)

theorem measurable_truncatedVolume (r : ℝ) : Measurable (truncatedVolume r) := by
  apply (measurable_of_countable (fun n : ℕ∞ => (n.toNat : ℝ))).comp
  apply measurable_encard_family
  intro x
  by_cases hx : x ∈ latticeBox r
  · simpa only [mem_inter_iff, hx, and_true] using measurableSet_mem_originCluster x
  · simp [hx]

theorem truncatedVolume_nonneg (r : ℝ) (ω : Config) : 0 ≤ truncatedVolume r ω := by
  unfold truncatedVolume
  positivity

theorem truncatedVolume_le_boxCount (r : ℝ) (ω : Config) :
    truncatedVolume r ω ≤ (latticeBox r).ncard := by
  unfold truncatedVolume
  apply Nat.cast_le.mpr
  apply ENat.toNat_le_of_le_natCast
  rw [(finite_latticeBox r).cast_ncard_eq]
  exact Set.encard_mono inter_subset_right

theorem integrable_truncatedVolume_pow (r : ℝ) (k : ℕ)
    (μ : Measure Config) [IsFiniteMeasure μ] : Integrable (fun ω => truncatedVolume r ω ^ k) μ := by
  refine (integrable_const (((latticeBox r).ncard : ℝ) ^ k)).mono'
    ((measurable_truncatedVolume r).pow_const k).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (pow_nonneg (truncatedVolume_nonneg ..) _)]
  exact pow_le_pow_left₀ (truncatedVolume_nonneg ..) (truncatedVolume_le_boxCount ..) k

/-- FISHER (9)'s elementary inclusion: in the radius shell, the whole
cluster is already inside B_(2r), so there is no truncation error. -/
theorem truncatedVolume_eq_on_shell {r : ℝ} (hr : 0 ≤ r) {ω : Config}
    (h : ω ∈ radialShell clusterRadius r) :
    ((clusterVolume ω).toNat : ℝ) = truncatedVolume (2*r) ω := by
  have hsub := originCluster_subset_box_of_radius_le (r := 2*r) (by positivity)
    (show clusterRadius ω ≤ ENNReal.ofReal (2*r) from h.2.le)
  unfold clusterVolume truncatedVolume
  rw [inter_eq_left.mpr hsub]

def armExponent : ℝ := 5/48

def volumeExponent : ℝ := 91/48

/-- Real unnormalized probability of a finite cluster of size n and
radius between r and 2r for independent triangular site percolation. -/
def shellMass (p : Set.Icc (0 : ℝ) 1) (r : ℝ) : ℕ → ℝ :=
  radialShellMass (siteLaw p) clusterRadius clusterVolume r

def lastShellMass (p : Set.Icc (0 : ℝ) 1) (r : ℝ) : ℕ → ℝ :=
  terminalShellMass (siteLaw p) clusterRadius clusterVolume r

/-- R404 PROOF §5 (9) for the actual triangular site law.
The remaining hypotheses are on exterior records and a moment of the
actual whole-plane-connected count in B_(2r), not on abstract Y or on
the target shell probabilities. -/
theorem triangular_shell_eq9_of_reservoir_inputs {p : Set.Icc (0 : ℝ) 1}
    {r κ η c s₀ Cmass Cbad S D : ℝ} (j k n : ℕ)
    (hr : 0 < r) (hκ : 0 < κ) (hη : 0 < η) (hc : 0 < c) (hn : 0 < n)
    (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hk : D * ((j+2 : ℕ) : ℝ) ≤ k)
    (inputs : FiniteReservoirInputs (siteLaw p) (radialShell clusterRadius r)
      clusterVolume r armExponent volumeExponent κ η c s₀ Cmass Cbad)
    (moment : (∫ ω, truncatedVolume (2*r) ω ^ k ∂siteLaw p) ≤
      S * r ^ (-armExponent) * (r ^ volumeExponent) ^ k) :
    let γ := reservoirRate κ η c
    let E := reservoirPrefactor κ η c s₀ Cmass Cbad
    |diff j (shellMass p r) n| ≤ shellConstant j
      (fourierConstant volumeExponent γ j * E) (fourierConstant volumeExponent γ (j+1) * E) S *
        r ^ (-(armExponent + volumeExponent * (1 + j))) *
        min 1 ((r ^ volumeExponent / (n : ℝ)) ^ D) :=
  radialShell_eq9_of_reservoir_inputs measurable_clusterRadius measurable_clusterVolume
    j k n hr hκ hη hc (by norm_num [volumeExponent]) hn h₁ h₂ hS hD hk inputs
    (truncatedVolume_nonneg (2*r)) (fun ω hw => (truncatedVolume_eq_on_shell hr.le hw.1).le)
    (integrable_truncatedVolume_pow (2*r) k (siteLaw p)) moment

/-- The actual terminal triangular shell bound (no minimum factor). -/
theorem triangular_last_shell_diff_bound {p : Set.Icc (0 : ℝ) 1}
    {r κ η c s₀ Cmass Cbad : ℝ} (j n : ℕ) (hr : 0 < r)
    (hκ : 0 < κ) (hη : 0 < η) (hc : 0 < c) (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad)
    (I : CountableReservoirInputs (PhaseIntegralGap κ) (siteLaw p)
      (terminalShell clusterRadius r) clusterVolume r armExponent volumeExponent η c s₀ Cmass Cbad) :
    |diff j (lastShellMass p r) n| ≤
      fourierConstant volumeExponent (reservoirRate κ η c) j * reservoirPrefactor κ η c s₀ Cmass Cbad *
        r ^ (-(armExponent + volumeExponent * (1 + j))) :=
  terminalShell_diff_bound measurable_clusterRadius measurable_clusterVolume j n hr
    (by norm_num [volumeExponent]) hκ hη hc h₁ h₂ I

#print axioms truncatedVolume_eq_on_shell
#print axioms triangular_shell_eq9_of_reservoir_inputs
#print axioms triangular_last_shell_diff_bound

end KiwiLean.R404.Triangular
