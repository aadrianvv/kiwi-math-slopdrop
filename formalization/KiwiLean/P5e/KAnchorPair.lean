import KiwiLean.P5e.KAnchorTrial

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open Bonus Metric

variable {Q : Direction d} {p C₀ H M : ℝ} {μ : ℝ → Measure (Ambient d)}
    {C : Cone.Corridor Q.K Q.v p C₀ μ} {k : ℕ} {r : ℝ≥0} {x y : Path d}

def UnitCap (Q : Direction d) (p C₀ : ℝ) :=
  ∀ k : ℕ, 0 < k → (world d).real
    {x | ∃ t ≤ clock (exitTime Q) x k, C₀*(k:ℝ)^(1/p) < ‖toEuclidean d (x t)‖} ≤ 1/16

theorem admitted_lower (hg : Greedy Q p) (hC : 0 ≤ C₀) (hcap : UnitCap Q p C₀)
    (hk : 0 < k) (hH : 0 < H) (hpay : 1/4 ≤ clippedPay Q k H) :
    (1/16:ℝ)^32 ≤ (world d).real (admitted Q (exitTime Q) k H (C₀*(k:ℝ)^(1/p))) := by
  have hh := block_lower (greedy_pieces hg) (greedy_steps hg) hH
    (by positivity : 0 ≤ C₀*(k:ℝ)^(1/p)) hpay (hcap k hk)
  have he := epoch_measure (wiener_spec (High.identityMatrix d)) hg.stop hg.finite (32*k)
    (Insertion Q (exitTime Q) k H (C₀*(k:ℝ)^(1/p)))
  exact hh.trans_eq (congrArg ENNReal.toReal he.symm)

theorem span_scale (C : Cone.Corridor Q.K Q.v p C₀ μ)
    (hp : 0 < p) (hk : 0 < k) :
    C.D ≤ √(spanTime C.D p k : ℝ) ∧
      32*(C₀*(k:ℝ)^(1/p)) ≤ √(spanTime C.D p k : ℝ)*C.η := by
  have hd := zero_lt_one.trans_le C.pos.2.2.2.2
  have hu : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [spanTime,Real.coe_toNNReal _ (sq_nonneg _),Real.sqrt_sq (by positivity)]
  constructor
  · exact le_mul_of_one_le_right hd.le (Real.one_le_rpow hu (by positivity))
  · have hh := mul_le_mul_of_nonneg_right C.caps.le (by positivity : 0 ≤ (k:ℝ)^(1/p))
    linarith only [hh]

theorem trial_pair (hg : Greedy Q p) (hp : 0 < p) (hC : 0 ≤ C₀) (hcap : UnitCap Q p C₀)
    (C : Cone.Corridor Q.K Q.v p C₀ (weighted Q.v Q.K)) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ (k : ℕ) (H : ℝ), 0 < k → 0 < H →
      1/4 ≤ clippedPay Q k H → TrialPair Q k H a b := by
  obtain ⟨a,ha,hl⟩ := insertion_lower Q.cone C
  refine ⟨a,ha,a*(1/16:ℝ)^32,by positivity,?_⟩
  intro k H hk hH hpay
  let r := spanTime C.D p k
  let M := C₀*(k:ℝ)^(1/p)
  let A := admitted Q (exitTime Q) k H M
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 < r := span_pos C.pos.2.2.2.2 hk' p
  obtain ⟨hd,hm⟩ := span_scale (Q := Q) C hp hk
  obtain ⟨hv,hy,hx⟩ := hl k hk' (hg.stop.epoch (32*k)) (admitted_decided Q hg.stop k H M)
    (fun _ hx => admitted_confined (C := C) hm hx)
  refine ⟨landing Q.v Q.K r C.y C.η,injected C r A,landing_decided Q.cone _ _ _ _,hv,hy,?_,
    fun _ hu _ hw => compatible C hr hd hm hH hu hw⟩
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_left (admitted_lower hg hC hcap hk hH hpay)
    (by positivity : 0 ≤ a/(k:ℝ))).trans hx

#print axioms trial_pair

end
end KiwiLean.P5e.KBonus
