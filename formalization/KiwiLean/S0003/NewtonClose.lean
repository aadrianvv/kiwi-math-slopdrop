import KiwiLean.S0003.NewtonOffsetUnion
import KiwiLean.S0003.NewtonComparison
import KiwiLean.S0003.ClusterUpper

/-! Comparing the two Euclidean definitions at first order is enough
for the cluster exponent. No exact equivalence theorem between the
polar variational definition and Newtonian energy is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Newton
open Set Filter Real MeasureTheory Arrangement Polar
open scoped ENNReal Topology

variable {α : Type*} {d : ℕ} {ζ B ε : ℝ}

def FirstOrder (d : ℕ) (ζ : ℝ) :=
  ∀ B : ℝ, ζ ≤ B → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ u in atTop, ∀ (A : Chart d) (Y : Finset (Coord d)),
      (∀ y ∈ cluster Y, ‖embed (A y)‖ ≤ B) → ∀ r : ℝ, 0 < r →
        ∃ q : ℝ, 0 < q ∧ q ≤ 2 ∧
          Newton.capacity (offsetUnion A Y u ζ r) = ENNReal.ofReal (r^(d-2)*q) ∧
          |u*(q-1) - betaRate d * (supportMean A Y - ζ)| ≤ ε

theorem price_close (hd : 3 ≤ d) (zp : 0 ≤ ζ) (hb : ζ ≤ B)
    (first : FirstOrder d ζ) (ep : 0 < ε) :
    ∀ᶠ u in atTop, ∀ (A : Chart d) (Y : Finset (Coord d)),
      (∀ y ∈ cluster Y, ‖embed (A y)‖ ≤ B) → ∀ r : ℝ, 0 < r →
        ∃ q : ℝ, 0 < q ∧ q ≤ 2 ∧
          Newton.capacity (offsetUnion A Y u ζ r) = ENNReal.ofReal (r^(d-2)*q) ∧
          |u*q - u*clusterCapacity A Y u ζ| ≤ ε := by
  have B₀ : Tendsto (fun u : ℝ => clusterError d B / u) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  filter_upwards [first B hb (ε/2) (by positivity),eventually_gt_atTop 0,
    eventually_ge_atTop (4*B),B₀.eventually (gt_mem_nhds (half_pos ep))]
    with u h up g small
  intro A Y b r rp
  obtain ⟨q,pos,k,eq,H⟩ := h A Y b r rp
  have K := (cluster_variation A Y hd up g zp hb b).trans small.le
  refine ⟨q,pos,k,eq,?_⟩
  rw [abs_le] at H K ⊢
  constructor <;> linarith

end KiwiLean.S0003.Newton
