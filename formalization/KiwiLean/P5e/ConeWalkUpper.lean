import KiwiLean.P5e.ConeCellRates
import KiwiLean.P5e.ConeWalkTransfer

/-! The weak dyadic mean rate for a general cone follows by applying
the polygonal invariance principle at each fixed coarse scale. No
Berry--Esseen estimate or restriction on the cone boundary is needed. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Finset Filter Real KiwiLean.P5d KiwiLean.P5e.Squash
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    {K : Set (VectorD d)}

theorem path_moment (hk : IsClosed K) (P : ProbabilityMeasure Ω) {X : Ω → ℕ → VectorD d}
    (hX : Measurable X) (N n : ℕ) :
    moment K N (pathLaw P X n) =
      ∫ ω, (cells K N (polygonal n (X ω)):ℝ)^2 ∂(P : Measure Ω) := by
  have hm := (polygonal_measurable n).comp hX
  exact integral_map hm.aemeasurable
    (square_int hk N ((P : Measure Ω).map (polygonal n ∘ X))).aestronglyMeasurable

theorem shift_geometric (h : WalkIID X (P : Measure Ω)) (hk : MeasurableSet K) (k m : ℕ) :
    Geometric (P : Measure Ω) (fun ω ↦ lis K (2^m) (shiftWord k (X ω)))
      (tailWidth (meanLis K P X (2^m))) := by
  intro j
  rw [(score hk).window_law (h.word (k+2^m)) (le_refl (k+2^m))]
  exact geometric h hk (2^m) j

theorem walk_recurrence (hk₀ : Pointed K) (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) (k : ℕ) :
    ∀ᶠ m in atTop, meanLis K P X (2^(k+m)) ≤ 55 * avg K B k * (((k:ℝ)+1) * meanLis K P X (2^m)) := by
  have hk : 0 < (2:ℕ)^k := by positivity
  have h₁ : 1 ≤ avg K B k := mean_one hk₀.closed B hk
  have hp := h.dyadic_invariance hB
  have ht : Tendsto (fun m ↦ k+m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_add_left m k) tendsto_id
  filter_upwards [ht.eventually (moment_upper hk₀.closed (2^k) hp 1 one_pos)] with m hlim
  let W (ω : Ω) := polygonal (2^(k+m)) (X ω)
  let Z (c : Fin (2^k)) (ω : Ω) := lis K (2^m) (shiftWord (2^m*c.val) (X ω))
  have hz (c : Fin (2^k)) (j : ℕ) : MeasurableSet {ω | j ≤ Z c ω} := by
    have hh : Measurable (fun ω ↦ shiftWord (2^m*c.val) (X ω)) :=
      measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply (2^m*c.val+i)).comp h.measurable)
    exact ((score hk₀.closed.measurableSet).measurable (2^m) j).preimage hh
  have h₂ := mean_ge_one h hk₀.closed.measurableSet (2^m) (by positivity)
  obtain ⟨hzi,hzb⟩ := max_moment (k := k) (Z := Z)
    (by rw [Fintype.card_fin]) h₂ (fun c ω ↦ (score hk₀.closed.measurableSet).bound (2^m)
      (shiftWord (2^m*c.val) (X ω))) hz (fun c ↦ shift_geometric h hk₀.closed.measurableSet (2^m*c.val) m)
  have hwm : Measurable W := (polygonal_measurable _).comp h.measurable
  have hwi : Integrable (fun ω ↦ (cells K (2^k) (W ω):ℝ)^2) (P : Measure Ω) :=
    integrable_layers (φ := fun i ↦ (i:ℝ)^2) _ (fun ω ↦ cells_le K (2^k) (W ω))
      (fun j ↦ (cells_closed hk₀.closed _ j).measurableSet.preimage hwm) (by norm_num)
  have hwb : (∫ ω, (cells K (2^k) (W ω):ℝ)^2 ∂(P : Measure Ω)) ≤ 55*(avg K B k)^2 := by
    change moment K (2^k) (pathLaw P X (2^(k+m))) ≤ moment K (2^k) B + 1 at hlim
    rw [path_moment hk₀.closed P h.measurable] at hlim
    have hb : moment K (2^k) B ≤ 54*(avg K B k)^2 := cell_second hk₀ hB hk
    exact hlim.trans (by nlinarith only [hb,h₁])
  have hzb' := hzb.trans (mul_le_mul_of_nonneg_right (by norm_num : (54:ℝ) ≤ 55)
    (sq_nonneg _))
  apply product_moment (X := fun ω ↦ (cells K (2^k) (W ω):ℝ))
    (Y := fun ω ↦ ((univ.sup (fun c ↦ Z c ω):ℕ):ℝ))
    (F := fun ω ↦ (lis K (2^(k+m)) (X ω):ℝ))
    (zero_lt_one.trans_le h₁)
    (mul_pos (by positivity : 0 < (k:ℝ)+1) (zero_lt_one.trans_le h₂))
    ((score hk₀.closed.measurableSet).integrable h.measurable _) hwi hzi _ hwb hzb'
  intro ω
  have hle : lis K (2^(k+m)) (X ω) ≤
      cells K (2^k) (W ω) * univ.sup (fun c ↦ Z c ω) :=
    (sample_dyadic hk₀ k m (by positivity) (polygonal_samples _ (X ω))).trans (Nat.mul_le_mul_left _
      (block_sup K (2^k) (2^m) (X ω)))
  exact_mod_cast hle

theorem weak_rate (hk : Pointed K) (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) :
    RateUpper (fun m ↦ meanLis K P X (2^m)) (exponent K B) := by
  have hw : WindowUpper (avg K B) (fun m ↦ meanLis K P X (2^m)) := by
    intro k
    filter_upwards [walk_recurrence hk h hB k] with m hm
    exact hm.trans_eq (by unfold inflated; ring)
  exact fun _ hc ↦ hw.eventually_lt (avg_one hk.closed B)
    (fun _ ↦ mean_ge_one h hk.closed.measurableSet _ (by positivity)) hc

theorem limits_of_strict_rate (hk : Pointed K) (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hl : RateLower (fun m ↦ meanLis (interior K) P X (2^m)) (exponent K B)) :
    Tendsto (fun n : ℕ ↦ log (meanLis (interior K) P X n) / log n) atTop (𝓝 (exponent K B)) ∧
    Tendsto (fun n : ℕ ↦ log (meanLis K P X n) / log n) atTop (𝓝 (exponent K B)) ∧
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (lis (interior K) n (X ω)) / log n) atTop (𝓝 (exponent K B)) ∧
      Tendsto (fun n : ℕ ↦ log (lis K n (X ω)) / log n) atTop (𝓝 (exponent K B)) :=
  walk_limits h hk.closed (exponent_nonneg hk.closed B) hl (weak_rate hk h hB)

#print axioms weak_rate
#print axioms limits_of_strict_rate
end
end KiwiLean.P5e.KOrder