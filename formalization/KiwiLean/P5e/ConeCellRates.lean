import KiwiLean.P5e.ConeCellBlocks

/-! The weak cell exponent is a limit, by the same uniform product
moment bound as for the orthant. The shape of the cone enters only
through the closed relation, translation and positive scaling. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Finset Filter Real KiwiLean.P5d KiwiLean.P5e.Squash
open scoped Topology
noncomputable section

variable {d : ℕ} {K : Set (VectorD d)}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem recurrence (hk₀ : Pointed K) (hB : BrownianMesh X μ B) (k m : ℕ) :
    avg K B (k+m) ≤ 54 * avg K B k * (((k:ℝ)+1) * avg K B m) := by
  have hk : 0 < (2:ℕ)^k := by positivity
  have hm : 0 < (2:ℕ)^m := by positivity
  let Z (b : Fin (2^k)) (f : WalkPath d) := cells K (2^m) (segment hk b f)
  have hz (b : Fin (2^k)) (j : ℕ) : MeasurableSet {f | j ≤ Z b f} :=
    (cells_closed hk₀.closed _ _).measurableSet.preimage (segment_measurable hk b)
  have hg (b : Fin (2^k)) :
      Geometric (B : Measure (WalkPath d)) (Z b) (tailWidth (avg K B m)) := by
    intro j
    have hh := cell_geometric hk₀ hB hm j
    rw [← hB.segment_map hk b] at hh
    change ((B : Measure (WalkPath d)).map (segment hk b)).real
      {f | j*tailWidth (avg K B m) ≤ cells K (2^m) f} ≤ _ at hh
    rw [measureReal_def,Measure.map_apply (segment_measurable hk b)
      (cells_closed hk₀.closed _ _).measurableSet] at hh
    exact hh
  have h₁ := mean_one hk₀.closed B hk
  have h₂ := mean_one hk₀.closed B hm
  obtain ⟨hzi,hzb⟩ := max_moment (k := k) (Z := Z)
    (by rw [Fintype.card_fin]) h₂ (fun b f ↦ cells_le K (2^m) (segment hk b f)) hz hg
  have hp : 0 < avg K B k := zero_lt_one.trans_le h₁
  have hq : 0 < avg K B m := zero_lt_one.trans_le h₂
  unfold avg
  rw [pow_add]
  apply product_moment (X := fun f : WalkPath d ↦ (cells K (2^k) f:ℝ))
    (Y := fun f ↦ ((univ.sup (fun b ↦ Z b f):ℕ):ℝ))
    (F := fun f ↦ (cells K (2^k*2^m) f:ℝ))
    hp (mul_pos (by positivity : 0 < (k:ℝ)+1) hq)
    (count_integrable _ (cells_le K _) (fun j ↦ (cells_closed hk₀.closed _ j).measurableSet))
    (square_int hk₀.closed _ _) hzi _ (cell_second hk₀ hB hk) hzb
  intro f
  have hle : cells K (2^k*2^m) f ≤ cells K (2^k) f * univ.sup (fun b ↦ Z b f) :=
    cell_product hk₀ hk hm f
  exact_mod_cast hle

theorem windows (hk : Pointed K) (hB : BrownianMesh X μ B) : WindowUpper (avg K B) (avg K B) := by
  intro k
  apply Eventually.of_forall
  intro m
  refine (recurrence hk hB k m).trans ?_
  have h₁ := zero_lt_one.trans_le (avg_one hk.closed B k)
  have h₂ := zero_lt_one.trans_le (avg_one hk.closed B m)
  have hp : 0 ≤ avg K B k * ((k:ℝ)+1) * avg K B m := by positivity
  unfold inflated
  linarith only [hp]

theorem growth (hk : Pointed K) (hB : BrownianMesh X μ B) :
    Tendsto (fun m : ℕ ↦ logb 2 (avg K B m) / m) atTop (𝓝 (exponent K B)) :=
  (windows hk hB).tendsto_self (avg_one hk.closed B)

theorem ae_cells_upper (hk : Pointed K) (hB : BrownianMesh X μ B) :
    ∀ᵐ f : WalkPath d ∂(B : Measure (WalkPath d)),
      RateUpper (fun m ↦ (cells K (2^m) f:ℝ)) (exponent K B) := by
  have hh : RateUpper (avg K B) (exponent K B) := fun _ hc ↦
    (growth hk hB).eventually_lt_const hc
  exact ae_geometric_upper (Z := fun n ↦ cells K (2^n))
    (fun n ↦ cell_geometric hk hB (by positivity)) (avg_one hk.closed B)
    (fun _ f ↦ cells_pos K (by positivity) f) hh

#print axioms recurrence
#print axioms growth
#print axioms ae_cells_upper
end
end KiwiLean.P5e.KOrder