import KiwiLean.P5e.RestartGrid
import KiwiLean.P5e.RestartWindow
import KiwiLean.P5e.RestartHit

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

open scoped Function

variable {τ : Path → ℝ≥0∞} {A D : Set Path} {N : ℕ}

/-- Only successes of a stopped trial are included in A. Such success
must occur in finite time, and be decided by the then-observed path. -/
def Decided (τ : Path → ℝ≥0∞) (A : Set Path) : Prop :=
  MeasurableSet A ∧ ∀ x ∈ A, τ x ≠ ∞ ∧ ∀ y, Agree (τ x).toNNReal x y → y ∈ A

def atom (τ : Path → ℝ≥0∞) (A : Set Path) (N k : ℕ) :=
  A ∩ {x | grid N (τ x).toNNReal = k}

theorem atom_known (ht : Stop τ) (ha : Decided τ A) (hn : 0 < N) (k : ℕ) :
    Known ((k:ℝ≥0)/N) (atom τ A N k) := by
  have he {x y : Path} (hx : x ∈ atom τ A N k) (h : Agree ((k:ℝ≥0)/N) x y) :
      y ∈ atom τ A N k := by
    obtain ⟨hf,hs⟩ := ha.2 x hx.1
    have hg : grid N (τ x).toNNReal = k := hx.2
    have hu := (grid_le hn (τ x).toNNReal k).mp hg.le
    have hh : Agree (τ x).toNNReal x y := fun t h' => h t (h'.trans hu)
    refine ⟨hs y hh,?_⟩
    change grid N (τ y).toNNReal = k
    rw [ht.equal_of_agree hf hh]
    exact hg
  exact ⟨ha.1.inter (measurableSet_eq_fun
    ((grid_meas N).comp (ENNReal.measurable_toNNReal.comp ht.meas)) measurable_const),
    fun _ _ h => ⟨fun hx => he hx h,fun hy => he hy (fun t ht' => (h t ht').symm)⟩⟩

theorem atom_sum (P : Measure Path) (ht : Stop τ) (ha : MeasurableSet A) (N : ℕ) :
    P A = ∑' k, P (atom τ A N k) := by
  have he : A = ⋃ k, atom τ A N k := by
    ext x
    simp [atom]
  have hd : Pairwise (Disjoint on (atom τ A N)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    have h₁ : grid N (τ x).toNNReal = i := hi.2
    have h₂ : grid N (τ x).toNNReal = j := hj.2
    exact hij (h₁.symm.trans h₂)
  exact (congrArg P he).trans (measure_iUnion hd fun _ => ha.inter
    (measurableSet_eq_fun ((grid_meas N).comp
      (ENNReal.measurable_toNNReal.comp ht.meas)) measurable_const))

def rounded (τ : Path → ℝ≥0∞) (N : ℕ) (x : Path) := shift x (roundUp N (τ x).toNNReal)

theorem rounded_meas (ht : Stop τ) (N : ℕ) : Measurable (rounded τ N) :=
  shift_meas measurable_id ((roundUp_meas N).comp (ENNReal.measurable_toNNReal.comp ht.meas))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece}

theorem rounded_map (hB : BrownianMesh X μ B) (ht : Stop τ)
    (ha : Decided τ A) (hn : 0 < N) :
    ((Law B).restrict A).map (rounded τ N) = Law B A • Law B := by
  ext D hD
  rw [Measure.map_apply (rounded_meas ht N) hD,
    Measure.restrict_apply (hD.preimage (rounded_meas ht N)),inter_comm,
    Measure.smul_apply,smul_eq_mul,atom_sum (Law B) ht ha.1 N,← ENNReal.tsum_mul_right,
    atom_sum (Law B) ht (ha.1.inter (hD.preimage (rounded_meas ht N))) N]
  refine tsum_congr fun k => ?_
  have he : atom τ (A ∩ rounded τ N ⁻¹' D) N k =
      atom τ A N k ∩ (fun x => shift x ((k:ℝ≥0)/N)) ⁻¹' D := by
    ext x
    by_cases h : grid N (τ x).toNNReal = k <;>
      simp [atom,h,rounded,roundUp]
  rw [he]
  exact shift_grid hB hn k (atom_known ht ha hn k) hD

/-- Eventwise restart on the entire continuous future. No division by
the probability of A, and no global finiteness hypothesis on the stop. -/
theorem restart_map (hB : BrownianMesh X μ B) (ht : Stop τ) (ha : Decided τ A) :
    ((Law B).restrict A).map (fresh τ) = Law B A • Law B := by
  let : IsFiniteMeasure (Law B A • Law B) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact measure_lt_top _ _⟩
  refine map_limit (fresh_meas ht) (rounded_meas ht)
    ((eventually_gt_atTop 0).mono fun _ hn => rounded_map hB ht ha hn) ?_
  intro x
  have he : Tendsto (fun n => (x,roundUp n (τ x).toNNReal)) atTop
      (𝓝 (x,(τ x).toNNReal)) :=
    (tendsto_const_nhds (x := x)).prodMk_nhds (roundUp_lim (τ x).toNNReal)
  exact (shift_continuous.tendsto _).comp he

theorem restart (hB : BrownianMesh X μ B) (ht : Stop τ)
    (ha : Decided τ A) (hD : MeasurableSet D) :
    Law B (A ∩ fresh τ ⁻¹' D) = Law B A * Law B D := by
  have he := congrArg (fun P : Measure Path => P D) (restart_map hB ht ha)
  change ((Law B).restrict A).map (fresh τ) D = (Law B A • Law B) D at he
  rwa [Measure.map_apply (fresh_meas ht) hD,Measure.restrict_apply
    (hD.preimage (fresh_meas ht)),inter_comm,Measure.smul_apply,smul_eq_mul] at he

#print axioms restart

end
end KiwiLean.P5e.Restart
