import KiwiLean.R404.Dec23GPSUnmarkedDiskRatio
import KiwiLean.R404.Dec23GPSPhysicalOmittedPrice

/-! Discrete signed GPS cutoff approximation on every finite time window,
with just fixed-inner unmarked critical powers and (ordinary unmarked)
annular gluing as geometric prior. The kernel estimates and center omission
are derived from genuine triangular-site configurations. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSQuad GPSLocal GPSScale

theorem dyadic_static_constants {D : ℝ→Set Site} {B : ℝ} {N : ℕ} {l h G : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (P : UnmarkedDiskPrior D N l h G) :
    ∃A:ℝ,1≤A ∧ 25*alpha^8≤A ∧ alpha^5≤2*A ∧ ∀i j:ℕ, i+5<j →
      (siteLaw half).real (staticEvent (4*2^i) (2^(j-3)))≤A*(alpha^i/alpha^j) := by
  obtain ⟨C,c0,power⟩:=unmarked_static_power disks P
  let A:=max 1 (max (25*alpha^8) (C*(32:ℝ)^(5/4:ℝ)))
  obtain ⟨a1,_,_,_⟩:=choices
  have ap : 0<alpha := zero_lt_one.trans_le a1
  have am : 25*alpha^8≤A := (le_max_left _ _).trans (le_max_right _ _)
  have ss : alpha^5≤alpha^8 := pow_le_pow_right₀ a1 (by decide)
  refine ⟨A,le_max_left _ _,am,by nlinarith only [ss,am,pow_nonneg ap.le 8],?_⟩
  intro i j width
  have H := Nat.pow_lt_pow_right (by decide : 1<2) (show i+2<j-3 by omega)
  have gap : 4*2^i<2^(j-3) := by rwa [pow_add,mul_comm (2^i)] at H
  have R:=power _ _ (by have := Nat.one_le_pow i 2 (by decide);omega : 1≤4*2^i) gap
  have e : ((4*2^i:ℕ):ℝ)/((2^(j-3):ℕ):ℝ)=32*((2:ℕ)^i:ℝ)/((2:ℕ)^j:ℝ) := by
    have eq : ((2:ℕ)^j:ℝ)=((2:ℕ)^(j-3):ℝ)*8 := by
      conv_lhs => rw [show j=(j-3)+3 by omega,pow_add]
      push_cast;ring
    rw [eq];push_cast;field_simp;ring
  refine R.trans ?_
  rw [e,Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by norm_num : (0:ℝ)≤32) (by positivity)]
  have l := mul_le_mul_of_nonneg_right
    (show C*(32:ℝ)^(5/4:ℝ)≤A from (le_max_right _ _).trans (le_max_right _ _))
    (show 0≤alpha^i/alpha^j by positivity)
  rw [alpha,dyadic_rpow,dyadic_rpow] at l ⊢
  linarith only [l]

theorem signed_window_of_unmarked_disks {D : ℝ→Set Site} {B : ℝ} {N : ℕ} {l h G : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (P : UnmarkedDiskPrior D N l h G)
    (d : Set (Quad Plane)) (hd : Dense d) {δ : ℝ} (dp : 0<δ)
    {T M : ℝ} (non : 0≤T) (M0 : 0≤M) {rate : ℝ→ℝ} (rate0 : ∀R,0≤rate R)
    (rate_bound : ∀ᶠ R in atTop,rate R*R^(3/4:ℝ)≤M)
    (keep : ℝ→ℝ→Config→Set Site) (meas : ∀e R i, MeasurableSet {w | i∈keep e R w})
    (includes : ∀e>0, ∀ᶠ R in atTop, ∀i w, physicalArms i (microRadius e R) w → i∈keep e R w) :
    ∀ε>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,∀rp:0<R,
      markLaw.real {m|∃s∈Icc (-T) T, δ≤dist (encode R rp (process (rate R) (rate0 R) m s))
        (encode R rp (signedCut (rate R) (rate0 R) (keep e R) m s))}≤ε := by
  obtain ⟨A,A1,coef,short,static⟩:=dyadic_static_constants disks P
  exact signed_window_of_static A A1 coef short static d hd dp non M0 rate0 rate_bound keep meas includes

#print axioms signed_window_of_unmarked_disks
end KiwiLean.R404.Triangular.GPSPlane
