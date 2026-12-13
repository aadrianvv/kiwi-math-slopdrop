import KiwiLean.P5e.KAnchorGain
import KiwiLean.P5e.ConeGrowthWitness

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

def Horizon (Q : Direction d) (p A : ℝ) :=
  ∀ k : ℕ, 0 < k → (world d).real
    {x | A*(k:ℝ)^(2/p) < (clock (exitTime Q) x k:ℝ)} ≤ 1/16

theorem growth (hg : Greedy Q p) (hp : 0 < p) (hC : 0 ≤ C₀)
    (hcap : UnitCap Q p C₀) (C : Cone.Corridor Q.K Q.v p C₀ (weighted Q.v Q.K))
    {A : ℝ} (hA : 1 ≤ A) (ht : Horizon Q p A) :
    ∃ ε > (0:ℝ), KOrder.GrowthWitness ((toEuclidean d) ⁻¹' Q.K)
      ((EuclideanSpace.equiv (Fin d) ℝ) Q.v) (standard d) p ε := by
  obtain ⟨ε,hε,hh⟩ := anchored_gain hg hp hC hcap C
  refine ⟨ε,hε,KOrder.growth_of_euclidean ⟨A,hA,?_⟩⟩
  intro j
  let k := (3:ℕ)^j
  let H := (k:ℝ)^(1+ε)
  let L := A*(k:ℝ)^(2/p)
  let T (x : Path d) := clock (exitTime Q) x k
  let G (x : Path d) := (score Q x 0 (T x):ℝ)
  have hk : 0 < k := by unfold k; positivity
  have hH : 0 < H := by unfold H; positivity
  have hT : Measurable T :=
    Finset.measurable_fun_sum (Finset.range k) (fun i _ => (parts_meas hg.stop i).fst)
  have hG : Measurable G :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      (measurable_score Q measurable_id (s := fun _ => 0) measurable_const hT)
  have hu : (world d).real {x | (T x:ℝ) ≤ L}ᶜ ≤ 1/16 := by
    have he : {x | (T x:ℝ) ≤ L}ᶜ = {x | L < (T x:ℝ)} := by ext; simp
    rw [he]
    exact ht k hk
  have hb : 1/4 ≤ (∫ x, min (G x) H ∂world d)/H := hh j
  have hc := quarter_cap hH hG (ae_of_all _ fun _ => Nat.cast_nonneg _) hb hu
  refine hc.trans (measureReal_mono ?_ (measure_ne_top (world d) _))
  rintro x ⟨hx,hx'⟩
  change H/8 ≤ (score Q x 0 (T x):ℝ) at hx
  rcases score_spec Q x 0 (T x) with hz|ha
  · rw [hz,Nat.cast_zero] at hx
    linarith
  obtain ⟨u,_,ht',hl⟩ := ha
  refine ⟨_,hx,u,?_,hl⟩
  intro i hi
  have hle : u i ≤ T x := (hl.mono hi le_rfl).trans_eq ht'
  exact (show (u i:ℝ) ≤ (T x:ℝ) from hle).trans hx'

#print axioms growth

end
end KiwiLean.P5e.KBonus
