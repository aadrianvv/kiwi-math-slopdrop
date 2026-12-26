import KiwiLean.S0003.WeightedBudget
import KiwiLean.S0003.ComparisonSmall

/-! A logarithmically weighted uniform error at the bottom of the
observation window. This also controls later times by monotonicity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ} {β d : ℕ} {V g κ J p : ℝ}

def windowError (β d : ℕ) (H U V g B κ A J C r : ℝ) :=
  relativeBudget V g C (2*U*r^β/V) (V/(κ*r^β)) (B*√(r^β))
    (U/κ * (level d A r 0 * deviation β J (2*H) (2*H*U) (U/(V*g)) r))

theorem window_rate (hr : Tendsto r l (𝓝[>] 0)) (hb : 0 < β) (hd : 0 < d)
    (vp : 0 < V) (gp : 0 < g) (kp : 0 < κ)
    (hj : 1 < J * β) (pow : p+1 < J * β) (H U B A C : ℝ) :
    Tendsto (fun i => log (1/r i)^p * windowError β d H U V g B κ A J C (r i)) l
      (𝓝 0) := by
  let w (i : ι) := log (1/r i)^p
  have nn : ∀ᶠ i in l, 0 ≤ w i := by
    filter_upwards [(radius_log hr).eventually (eventually_gt_atTop 0)] with i hi
    exact (rpow_pos_of_pos hi p).le
  obtain ⟨hx,_,hδ⟩ := match_scales hr hb hd hj H U V g B κ A 0
  have L := log_power_decay hr hb p
  have K : Tendsto (fun i => w i ^ 2 * r i ^ β) l (𝓝 0) := by
    refine (log_power_decay hr hb (p+p)).congr' ?_
    filter_upwards [(radius_log hr).eventually (eventually_gt_atTop 0)] with i hi
    rw [rpow_add hi,pow_two]
  unfold windowError
  apply weighted_budget nn hx hδ
  · have mp : ∀ᶠ i in l, 0 < r i ^ β :=
      (radius_power hr hb).eventually self_mem_nhdsWithin
    have ap : 0 < g/2*V/κ := by positivity
    refine (weighted_decay (b := g) ap nn mp L).congr fun i => ?_
    unfold w
    ring_nf
  · have M := (L.const_mul (2*U)).div_const V
    rw [mul_zero,zero_div] at M
    exact M.congr fun i => by unfold w;ring
  · have M := (K.const_mul (2*U)).div_const V
    rw [mul_zero,zero_div] at M
    exact M.congr fun i => by ring
  · have M := (weighted_sqrt nn K).const_mul B
    rw [mul_zero] at M
    exact M.congr fun i => by ring
  have M := (exponent_rate hr hb hd pow (2*H) (2*H*U) (U/(V*g)) A 0).const_mul (U/κ)
  rw [mul_zero] at M
  exact M.congr fun i => by unfold w;ring

#print axioms window_rate
end KiwiLean.S0003.Green
