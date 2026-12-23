import KiwiLean.R404.Dec23GPSPairPhysical
import KiwiLean.R404.Dec23GPSPhysicalWeakFifth

/-! Simplicity/separation of fired sites from precisely the published
unmarked four-arm disk priors at rooted and variable radii. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical Topology
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks GPSScale

theorem frozen_pair_inputs {D:ℝ→Set Site} {B:ℝ} {N:ℕ} (disks:PhysicalArm.DiskMasks D B)
    (native:UnmarkedMixedFour D N):
    ∃A≥0,∃M≥0,(∀n:ℕ,frozenCost half 0 (2^n)≤A/alpha^n) ∧
      (∀i j:ℕ,i<j→frozenCost half (2^i) (2^j)≤M*((2:ℝ)^i/(2:ℝ)^j)):=by
  obtain ⟨A,a0,micro⟩:=central_four_cost disks native
  obtain ⟨_,_,M,m0,_,outer⟩:=mixed_static_costs disks native
  refine ⟨A,a0,max 2 M,(by norm_num:(0:ℝ)≤2).trans (le_max_left _ _),?_,?_⟩
  · intro n
    have eq:frozen 0 0 (2^n)={w:Config|physicalArms 0 (2^n) w}:=by ext w;exact frozen_center 0 (2^n) w
    have op:1≤(2:ℕ)^n:=Nat.one_le_pow _ _ (by decide)
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le choices.1) _)).mpr
    change (siteLaw half).real (frozen 0 0 (2^n))*alpha^n≤A
    rw [eq,alpha,dyadic_rpow];exact micro _ op
  · intro i j ij
    have sep:(2:ℕ)^i<(2:ℕ)^j:=Nat.pow_lt_pow_right (by decide) ij
    have live:1≤(2:ℕ)^i:=Nat.one_le_pow _ _ (by decide)
    by_cases wide:(2:ℕ)^i+1<2^j
    · have sub:frozen 0 (2^i) (2^j)⊆staticEvent (2^i) (2^j):=fun w h=>static_dom live wide w h
      have pay:=(measureReal_mono (μ:=siteLaw half) sub).trans (outer _ _ live sep)
      push_cast at pay
      exact pay.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · have near:((2:ℕ)^j:ℝ)≤2*(2:ℝ)^i:=by exact_mod_cast (show (2:ℕ)^j≤2*2^i by omega)
      have good:1≤2*((2:ℝ)^i/(2:ℝ)^j):=by
        rw [←mul_div_assoc,le_div_iff₀ (by positivity)];simpa only [one_mul] using near
      exact measureReal_le_one.trans (good.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

theorem no_close_of_disks {D:ℝ→Set Site} {B:ℝ} {N:ℕ} (disks:PhysicalArm.DiskMasks D B) (P:UnmarkedMixedFour D N)
    (S:ℝ→Finset Site) (q:ℝ→Bias) {c C L:ℝ} (cp:0<c) (c0:0≤C)
    (size:∀ᶠ R in atTop,((S R).card:ℝ)≤C*R^2) (rate:∀ᶠ R in atTop,(q R).val*R^(3/4:ℝ)≤L):
    ∀δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,
      ((siteLaw half).prod (siteLaw (q R))).real (neighborAlarm (S R) ⌊e*R⌋₊ ⌊c*R⌋₊)<δ:=by
  obtain ⟨_,a0,_,m0,micro,outer⟩:=frozen_pair_inputs disks P
  exact no_close_switches S half q cp a0 m0 c0 micro outer size rate

#print axioms no_close_of_disks
end KiwiLean.R404.Triangular.GPSLocal
