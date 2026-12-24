import KiwiLean.R398.CircuitIteration
import KiwiLean.R398.WindowAssembly

/-! Logarithmically many verified fresh annular trials imply (17).
This removes the supplied common-circuit-coupling hypothesis from
the one-arm/diameter assembly. The independent inputs are the
exterior locality of the planar circuit selector, ordinary annular
RSW, the fixed-aspect attachment RSW, and the lattice transform. -/

namespace KiwiLean.R398.Arm

open Filter Set Real MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical Topology
noncomputable section

private theorem box_euclidean {n : ℕ} {R : ℝ} (hR : 2*(n:ℝ) ≤ R) :
    boxAround 0 n ⊆ disk R := by
  intro x hx
  have hh : (siteRadius x:ℝ) ≤ n := by exact_mod_cast mem_boxAround_zero.mp hx
  exact (euclideanRadius_le_lattice x).trans (by linarith)

private theorem euclidean_box {n : ℕ} {r : ℝ} (hr : 2*r ≤ (n:ℝ)) :
    disk r ⊆ boxAround 0 n := by
  intro x hx
  have hx' : euclideanRadius x ≤ r := hx
  have h := latticeRadius_le_twice_euclidean x
  exact mem_boxAround_zero.mpr (by exact_mod_cast (show (siteRadius x:ℝ) ≤ n by linarith))

private def trialSlope (γ : ℝ) : ℝ := γ/(2*log 1024)
private def trialCount (γ R : ℝ) : ℕ := ⌊trialSlope γ * log R⌋₊

private theorem trialSlope_pos {γ : ℝ} (hp : 0 < γ) : 0 < trialSlope γ :=
  div_pos hp (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

private theorem trialCount_size {γ R : ℝ} (hp : 0 < γ) (hR : 1 ≤ R) :
    (1024:ℝ)^trialCount γ R ≤ R^(γ/2) := by
  have tpos : 0 ≤ trialSlope γ * log R :=
    mul_nonneg (trialSlope_pos hp).le (log_nonneg hR)
  have Rp : 0 < R := by linarith
  have Lp : 0 < log 1024 := Real.log_pos (by norm_num)
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (1024:ℝ)^(trialSlope γ * log R) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le tpos)
    _ = _ := by
      rw [rpow_def_of_pos (by norm_num),rpow_def_of_pos Rp]
      congr 1
      unfold trialSlope
      field_simp [Lp.ne']

private theorem trialCount_error {γ R q : ℝ} (hR : 1 ≤ R) (q0 : 0 < q) (q1 : q ≤ 1) :
    q^trialCount γ R ≤ q⁻¹ * R^(log q * trialSlope γ) := by
  have Rp : 0 < R := by linarith
  let t := trialSlope γ * log R
  change q^⌊t⌋₊ ≤ _
  rw [← Real.rpow_natCast]
  have hfloor : t-1 ≤ (⌊t⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one t]
  calc
    _ ≤ q^(t-1) := rpow_le_rpow_of_exponent_ge q0 q1 hfloor
    _ = q^t / q := by rw [Real.rpow_sub q0,Real.rpow_one]
    _ = _ := by
      rw [rpow_def_of_pos q0,rpow_def_of_pos Rp,div_eq_mul_inv,mul_comm _ (q⁻¹)]
      congr 2
      unfold t
      ring

/-- The actual two-domain comparison coupling (17), reduced to
the unconditioned RSW events and exterior candidate geometry. -/
theorem commonCircuitPower_of_annularRSW {p c γ : ℝ}
    (rs : AttachmentRSW p) (search : AnnularSearchRSW c) (env : AnnularExteriorGeometry)
    (γ0 : 0 < γ) (γ1 : γ < 1) : ∃ β : ℝ, 0 < β ∧ CommonCircuitPower γ β := by
  let q := circuitFailureFactor p c
  have ⟨q0,q1⟩ := circuitFailureFactor_bounds rs search
  let β := -(log q * trialSlope γ)
  have βp : 0 < β := neg_pos.mpr (mul_neg_of_neg_of_pos (Real.log_neg q0 q1) (trialSlope_pos γ0))
  refine ⟨β,βp,q⁻¹,inv_pos.mpr q0,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),macroscopic_clearance,
    eventually_meso_clearance clearanceFraction_pos (half_pos γ0)] with R hR hClear hSize
  intro U V domU domV hRU hRV hRV'
  have sU : disk (clearanceFraction*R) ⊆ U :=
    hClear U domU (by rw [hRU]; linarith) (by rw [hRU]; linarith)
  have sV := hClear V domV hRV hRV'
  let ℓ := meso γ R
  let b := ⌈200*ℓ⌉₊
  let m := trialCount γ R
  have ℓ1 : 1 ≤ ℓ := Real.one_le_rpow hR (by linarith)
  have ℓ0 : 0 ≤ ℓ := by linarith
  have bL : 200*ℓ ≤ (b:ℝ) := Nat.le_ceil _
  have bU : (b:ℝ) ≤ 201*ℓ := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 200*ℓ by positivity)
    dsimp [b]
    linarith
  have hb : 5 ≤ b := by exact_mod_cast (show (5:ℝ) ≤ b by linarith)
  have subL : disk (100*ℓ) ⊆ boxAround 0 b := euclidean_box (by linarith)
  have subA : inner ℓ ⊆ boxAround 0 b := by
    apply Subset.trans _ subL
    intro x hx
    change euclideanRadius x ≤ 50*ℓ+1 at hx
    exact hx.trans (by linarith)
  have powBound : (1024:ℝ)^m ≤ R^(γ/2) := trialCount_size γ0 hR
  have hmul : ℓ * R^(γ/2) = meso (γ/2) R := by
    unfold ℓ meso
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  have htop : 2*((b*1024^m:ℕ):ℝ) ≤ clearanceFraction*R := calc
    _ = 2*(b:ℝ)*(1024:ℝ)^m := by push_cast; ring
    _ ≤ 2*(201*ℓ)*R^(γ/2) := by gcongr
    _ = 402*meso (γ/2) R := by rw [← hmul]; ring
    _ ≤ _ := by
      have hh : 0 ≤ meso (γ/2) R := by unfold meso; positivity
      linarith
  obtain ⟨pair,hPair⟩ := circuit_coupling_of_trials rs search env ℓ0 hb subL subA
    domU domV ((box_euclidean htop).trans sU) ((box_euclidean htop).trans sV)
  exact ⟨pair,hPair.trans (by simpa only [m,β,neg_neg] using trialCount_error (γ := γ) hR q0 q1.le)⟩

end
end KiwiLean.R398.Arm

namespace KiwiLean.R398

open Filter Set Real MeasureTheory
open scoped ENNReal Classical Topology
noncomputable section

/-- Complete discrete/common-circuit part of R398 plus the verified
§7–§9 transform reductions. The analytic input remains the precise
lattice transform (14), and the displayed geometric and RSW inputs
are ordinary unconditioned planar facts. -/
theorem oneArm_diameter_of_transform_planarRSW {c p q u : ℝ} (hc : 0 < c)
    (power : Arm.Transform.TransformPower c) (attach : Arm.AttachmentRSW p)
    (wide : Arm.WindowCrossRSW q) (search : Arm.AnnularSearchRSW u)
    (env : Arm.AnnularExteriorGeometry) :
    ∃ η cstar cdiam : ℝ, 0 < η ∧ 0 < cstar ∧ 0 < cdiam ∧ Arm.UniformPrefactor cstar η ∧
      Arm.DiskPrefactor cstar (min η 1) ∧
      Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient cstar n)) atTop (𝓝 cdiam) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
        |r^((5:ℝ)/48)*criticalLaw.real {ω | ENNReal.ofReal r < euclideanDiameter ω}/cdiam-1| ≤
          C*(log (log r)/log r)^2 ∧
        |r^((5:ℝ)/48)*criticalLaw.real (eitherColorDiameterEvent r)/(2*cdiam)-1| ≤
          C*(log (log r)/log r)^2 :=
  oneArm_diameter_of_transform_and_RSW hc power attach wide (fun _ hγ =>
    Arm.commonCircuitPower_of_annularRSW attach search env hγ.1 hγ.2)

end
end KiwiLean.R398
