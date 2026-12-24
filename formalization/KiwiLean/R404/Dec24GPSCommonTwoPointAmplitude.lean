import KiwiLean.R398.ArmDomain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Real.Sqrt

/-! No normalization is silently identified with another. GPS Prop. 5.3
and Camia Thm. 1.1 at physical distance two concern the *same* site pair.
Their ratio fixes the GPS box-to-Camia disk constant up to the two
published amplitudes. Lattice monotonicity upgrades exact integer meshes
to all real meshes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.AreaAmplitude
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

/-- At mesh 1/n the second site is physically at (2,0), not distance one. -/
def twoPoint (n : ℕ) : ℝ :=
  (siteLaw critical).real {ω | (((2*n : ℕ) : ℤ),(0:ℤ)) ∈ originCluster ω}

/-- Camia uses contact of the original closed hexagons with the circle,
not the distance of an extreme centre. -/
def camiaCircle (r : ℝ) : ℝ :=
  (siteLaw critical).real {ω | ∃ z ∈ originCluster ω, ∃ w ∈ tile z, ‖w‖ = r}

/-- Monotonicity available for every fixed microscopic seed with a nested
outer box; no isotropy at finite mesh is involved. -/
def reachFrom (seed : Set Site) (height : Site → ℝ) (r : ℝ) : ℝ :=
  (siteLaw critical).real {ω | ∃ z ∈ seed, ∃ w, Walk (openSites ω) z w ∧ r ≤ height w}
theorem reachFrom_antitone (seed : Set Site) (height : Site → ℝ) : Antitone (reachFrom seed height) := by
  intro r s hrs
  apply measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨z,hz,w,path,big⟩
  exact ⟨z,hz,w,path,hrs.trans big⟩

private theorem floor_lift {f : ℝ → ℝ} (desc : Antitone f) {p c : ℝ}
    (hi : Tendsto (fun n : ℕ => (n:ℝ)^p*f n) atTop (𝓝 c)) :
    Tendsto (fun r : ℝ => r^p*f r) atTop (𝓝 c) := by
  have move (k : ℝ → ℕ) (large : Tendsto k atTop atTop)
      (near : Tendsto (fun r : ℝ => (k r : ℝ)/r) atTop (𝓝 1)) :
      Tendsto (fun r : ℝ => r^p*f (k r)) atTop (𝓝 c) := by
    have rp : Tendsto (fun r : ℝ => ((k r:ℝ)/r)^p) atTop (𝓝 1) := by
      simpa only [Real.one_rpow] using near.rpow_const (p:=p) (Or.inl one_ne_zero)
    have h := (hi.comp large).div rp one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),large.eventually (eventually_gt_atTop (0:ℕ))] with r hr hkr
    change (k r:ℝ)^p*f (k r) / (((k r:ℝ)/r)^p) = r^p*f (k r)
    rw [Real.div_rpow (Nat.cast_nonneg _) hr.le]
    have hk : 0 < (k r:ℝ) := by exact_mod_cast hkr
    field_simp [(Real.rpow_pos_of_pos hk p).ne',(Real.rpow_pos_of_pos hr p).ne']
  have flo : Tendsto (fun r : ℝ => (⌊r⌋₊:ℝ)/r) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have nxt : Tendsto (fun r : ℝ => ((⌊r⌋₊+1:ℕ):ℝ)/r) atTop (𝓝 1) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using flo.add tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (move (fun r=>⌊r⌋₊+1) ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop) nxt)
    (move (fun r=>⌊r⌋₊) tendsto_nat_floor_atTop flo)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
    apply desc
    push_cast
    exact (Nat.lt_floor_add_one r).le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact mul_le_mul_of_nonneg_left (desc (Nat.floor_le hr.le)) (Real.rpow_nonneg hr.le _)

/-- The only two-point inputs are the constants in GPS Prop. 5.3 and
Camia Thm. 1.1 for the SAME original open cluster at separation two.
Consequently no square/disk finite-mesh equality or unit prefactor is
assumed. The exponent in `diskSharp` is Kiwi's sharp one-arm input. -/
theorem gps_amplitude_from_two_point_laws (den : ℝ → ℝ)
    (nonneg : ∀ r, 0 ≤ den r) (desc : Antitone den)
    {A B c p : ℝ} (goodA : 0 < A) (goodB : 0 < B) (goodc : 0 < c)
    (gps : Tendsto (fun n : ℕ => twoPoint n / den n ^ 2) atTop (𝓝 A))
    (camia : Tendsto (fun n : ℕ => twoPoint n / camiaCircle n ^ 2) atTop (𝓝 B))
    (diskSharp : Tendsto (fun r : ℝ => r^p * camiaCircle r) atTop (𝓝 c)) :
    0 < c * Real.sqrt (B/A) ∧ Tendsto (fun r : ℝ => r^p*den r) atTop (𝓝 (c*Real.sqrt (B/A))) := by
  have sq : Tendsto (fun n : ℕ => (den n / camiaCircle n)^2) atTop (𝓝 (B/A)) := by
    apply (camia.div gps goodA.ne').congr'
    filter_upwards [gps.eventually (lt_mem_nhds goodA),camia.eventually (lt_mem_nhds goodB)] with n hx hy
    have q : twoPoint n ≠ 0 := by intro h; simp [h] at hx
    have d : den n ≠ 0 := by intro h; simp [h] at hx
    have v : camiaCircle n ≠ 0 := by intro h; simp [h] at hy
    change twoPoint n / camiaCircle n ^ 2 / (twoPoint n / den n ^ 2) = (den n / camiaCircle n)^2
    field_simp [q,d,v]
  have ratio : Tendsto (fun n : ℕ => den n / camiaCircle n) atTop (𝓝 (Real.sqrt (B/A))) := by
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp sq).congr
    intro n
    exact Real.sqrt_sq (div_nonneg (nonneg _) (by unfold camiaCircle; positivity))
  refine ⟨mul_pos goodc (Real.sqrt_pos.mpr (div_pos goodB goodA)),floor_lift desc ?_⟩
  apply ((diskSharp.comp tendsto_natCast_atTop_atTop).mul ratio).congr'
  filter_upwards [camia.eventually (lt_mem_nhds goodB)] with n hy
  have v : camiaCircle n ≠ 0 := by intro h; simp [h] at hy
  change (n:ℝ)^p*camiaCircle n*(den n / camiaCircle n) = (n:ℝ)^p * den n
  field_simp [v]

#print axioms reachFrom_antitone
#print axioms gps_amplitude_from_two_point_laws
end KiwiLean.R404.Triangular.AreaAmplitude
end
