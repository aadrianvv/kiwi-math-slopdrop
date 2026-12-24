import KiwiLean.R404.Dec24GPSWiredPatternCoupling
import KiwiLean.R398.CircuitIteration
import Mathlib.Data.Nat.Log

/-! Scale-separated one-arm occupation reads. This is the consequence
needed from a block coupling, not a claim that the specific geometrical
outermost contour of GPS Proposition 5.2 coincides between domains. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal Classical

theorem block_occupation_mixing {p c ℓ : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) (lp : 1 ≤ ℓ) {b N : ℕ} (minB : 5 ≤ b)
    (cover : 200*ℓ ≤ (b:ℝ)) (separation : b ≤ N) {U V : Set Site} (u : Domain U) (v : Domain V)
    (inU : boxAround 0 N ⊆ U) (inV : boxAround 0 N ⊆ V) :
    ∀ B : Set (inner ℓ → Bool), MeasurableSet B →
      |(reachLaw U (100*ℓ)).real (occupiedPattern U (inner ℓ) ⁻¹' B) -
       (reachLaw V (100*ℓ)).real (occupiedPattern V (inner ℓ) ⁻¹' B)| ≤
        (circuitFailureFactor p c)^(Nat.log 1024 (N/b)) := by
  let m := Nat.log 1024 (N/b)
  have bp : 0<b := by omega
  have quotient : N/b ≠ 0 := (Nat.div_pos separation bp).ne'
  have top : b*1024^m ≤ N := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le bp).mp (Nat.pow_log_le_self _ quotient)
  have region : boxAround 0 (b*1024^m) ⊆ boxAround 0 N :=
    fun z hz => mem_boxAround_zero.mpr ((mem_boxAround_zero.mp hz).trans top)
  have target : disk (100*ℓ) ⊆ boxAround 0 b := by
    intro x hx
    apply mem_boxAround_zero.mpr
    have r : euclideanRadius x ≤ 100*ℓ := hx
    exact_mod_cast (show (siteRadius x:ℝ) ≤ (b:ℝ) by linarith only [latticeRadius_le_twice_euclidean x,r,cover])
  have ref : inner ℓ ⊆ disk (100*ℓ) := by
    intro x hx
    change euclideanRadius x ≤ 50*ℓ+1 at hx
    change euclideanRadius x ≤ 100*ℓ
    linarith only [hx,lp]
  obtain ⟨pair,err⟩ := circuit_coupling_of_trials rs search env (by linarith only [lp] : 0≤ℓ)
    minB target (ref.trans target) u v (region.trans inU) (region.trans inV)
  exact fun B mb => (whole_pattern_total_variation pair u v lp B mb).trans err

#print axioms block_occupation_mixing
end KiwiLean.R404.GPSOccupation
end
