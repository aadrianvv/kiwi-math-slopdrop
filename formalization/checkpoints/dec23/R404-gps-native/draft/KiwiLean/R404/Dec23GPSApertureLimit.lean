import KiwiLean.R404.Dec23GPSCircuitMultiClock
import KiwiLean.R404.Dec23GPSWindowFrameBudget
import KiwiLean.R404.Dec23GPSPhysicalDGLZCost
import KiwiLean.R404.Dec23GPSMixedOmission
import KiwiLean.R404.Dec23GPSShiftedGridKeep
import KiwiLean.R404.Dec23StripCircuitCore

/-! A physical truncation comparison at all observation times. Ordinary
fixed-microscopic DGLZ mixed-four powers and usual finite strip crossing
lower bounds enter; no marked multi-terminal law or distance-to-limit
assertion is assumed. The only leftover error is the explicit finite
outer/inner anchor aperture term. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSMarks RectPivotal

theorem signed_apertures_of_unmarked_disks {D:ℝ→Set Site} {B:ℝ} {d:ℕ}
    (disks:PhysicalArm.DiskMasks D B) (powers:UnmarkedMixedFour D d)
    {n:ℕ} (i0:Fin n) (W:ℝ→Finset Site) (frame:ℝ→Set Site) (c:ℝ→Fin n→Site)
    (a b M:ℝ→ℕ) (N:ℕ) {r β A L T:ℝ} (rp:0<r) (A0:0≤A) (L0:0≤L) (hT:0≤T)
    (rate:ℝ→ℝ) (hr:∀R,0≤rate R)
    (size:∀ᶠ R in atTop,((W R).card:ℝ)≤A*R^2) (clock:∀ᶠ R in atTop,rate R*R^(3/4:ℝ)≤L)
    (shift:ℝ→ℂ) (drift:∀e>0,‖shift e‖≤e/128)
    (geom:∀ᶠ R in atTop,let t:=macroRadius r R;2≤t ∧
      (∀z∈W R,boxAround z (t+1)⊆frame R) ∧ ((W R):Set Site)⊆frame R ∧
      (∀i,boxAround (c R i) (b R)⊆frame R) ∧
      (∀i,∃j,b R+a R/4<latticeDist (c R i) (c R j)) ∧ 20≤a R ∧ 4*(t+1)<a R/4 ∧
      (∀k:Fin N,annularTrialScale (a R) k≤b R) ∧ 2*b R≤20*M R ∧ 1≤M R)
    (strip:∀ᶠ R in atTop,StripWindow (biasAt (rate R) (hr R) (-T)) β (M R))
    (p1:β≤1) (p0:0≤β):
    ∀δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,
      markLaw.real (apertureAlarm (W R) (frame R) (c R) (a R/4) (b R) T (rate R) (hr R)
        (Absolute.shiftedKeep e R (shift e)))≤δ+n*(1-(β^41)^4)^N:=by
  let q:=fun R=>activatedBias (rate R) T (hr R) hT
  let keep:=fun e R=>Absolute.shiftedKeep e R (shift e)
  have qc:∀ᶠ R in atTop,(q R).val*R^(3/4:ℝ)≤T*L:=by
    filter_upwards [clock,eventually_ge_atTop (0:ℝ)] with R bound R0
    have H:(q R).val≤T*rate R:=by
      change 1-Real.exp (-(rate R*T))≤_
      linarith only [Real.add_one_le_exp (-(rate R*T))]
    exact (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg R0 _)).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left bound hT)
  obtain ⟨K,K1,coef,short,sta⟩:=dyadic_mixed_constants disks powers
  have bill:=vanish_on_frames W q keep A0 (mul_nonneg hT L0) size qc
    (fun e ep=>(Absolute.shifted_retention ep (drift e ep)).mono (fun _ spine i w=>(spine i w).1))
    (mixed_omitted_point_vanishes K K1 coef short sta q qc) r rp
  intro δ dp
  filter_upwards [bill δ dp] with e charge
  filter_upwards [charge,geom,strip] with R paid layout sq
  rcases layout with ⟨ht,room,inside,boxes,apart,base,span,wide,scope,small⟩
  have bound:(β^41)^4≤1:=pow_le_one₀ (pow_nonneg p0 _) (pow_le_one₀ p0 p1)
  have success (i:Fin n) (k:Fin N):(β^41)^4≤(siteLaw (biasAt (rate R) (hr R) (-T))).real (openSurroundingCircuit (c R i) (annularTrialScale (a R) k)):=by
    have z:a R≤annularTrialScale (a R) k:=by simpa [annularTrialScale] using annularTrialScale_mono (a R) (Nat.zero_le k.val)
    exact sq.open_circuit small _ (base.trans z) (le_refl 20) (by have fw:=wide k;omega)
  exact (protected_box_bill i0 (W R) (frame R) (c R) _ _ _ N ht room inside boxes apart base span wide (hr R) hT bound
      (keep e R) (fun i=>Absolute.shiftedKeep_measurable e R (shift e) i) success).trans (add_le_add_right paid _)

#print axioms signed_apertures_of_unmarked_disks
end KiwiLean.R404.Triangular.GPSPlane
