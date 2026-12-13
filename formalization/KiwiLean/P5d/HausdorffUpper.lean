import KiwiLean.P5d.CellCover
import KiwiLean.P5d.ExponentUpper

/-! The cell-count upper rate bounds the dimension of every
coordinatewise monotonicity set on the same path. -/
namespace KiwiLean.P5d
open MeasureTheory MeasureTheory.Measure Filter Metric Real Finset
open scoped ENNReal NNReal Topology
noncomputable section

variable {d m : ℕ} {S : Set (↥unitInterval)} {f : WalkPath d} {b : ℝ≥0}

private theorem cell_sum_le (h : MonotoneOn f S) (hm : 0 < m)
    (hr : logb 2 (dyadic m f) / m ≤ b) :
    ∑ i : ↥(occupied (2^m) S), ediam (cell (2^m) i.val) ^ (b:ℝ) ≤ 1 := by
  have hp : 0 < (2:ℕ)^m := by positivity
  have hu : (dyadic m f:ℝ) ≤ ((2:ℝ)^m)^(b:ℝ) := by
    have hh := (logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (Nat.cast_pos.mpr (count_pos hp f))).mp ((div_le_iff₀ (by positivity)).mp hr)
    rw [mul_comm (b:ℝ),rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] at hh
    exact hh
  have hcard : ((occupied (2^m) S).card:ℝ) ≤ ((2:ℝ)^m)^(b:ℝ) :=
    (Nat.cast_le.mpr (occupied_le hp h)).trans hu
  let r := 1/((2:ℝ)^m)
  calc
    _ ≤ ∑ _i : ↥(occupied (2^m) S), (ENNReal.ofReal r) ^ (b:ℝ) := by
      exact sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow
        (by simpa only [r,Nat.cast_pow,Nat.cast_ofNat] using cell_ediam hp i.val) b.coe_nonneg)
    _ = ((occupied (2^m) S).card:ℝ≥0∞) * ENNReal.ofReal (r^(b:ℝ)) := by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
        ENNReal.ofReal_rpow_of_nonneg (by unfold r; positivity) b.coe_nonneg]
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      unfold r
      rw [one_div,Real.inv_rpow (by positivity),← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr hcard

theorem dimH_le_of_cell_rate {γ : ℝ} (h : MonotoneOn f S)
    (hr : RateUpper (fun m ↦ (dyadic m f:ℝ)) γ) : dimH S ≤ ENNReal.ofReal γ := by
  apply dimH_le
  intro b hb
  by_contra! hlt
  have hγ : γ < (b:ℝ) := by
    by_contra! he
    exact hlt.not_ge (by simpa using ENNReal.ofReal_le_ofReal he)
  let r (m : ℕ) := ENNReal.ofReal (1/((2:ℝ)^m))
  have ht : Tendsto r atTop (𝓝 0) := by
    have hh : Tendsto (fun m : ℕ ↦ 1/((2:ℝ)^m)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa [r] using (ENNReal.tendsto_ofReal hh)
  let T (m : ℕ) (i : ↥(occupied (2^m) S)) := cell (2^m) i.val
  have hm := hausdorffMeasure_le_liminf_sum (b:ℝ) S r ht T
    (Eventually.of_forall (fun m i ↦ by
      simpa only [T,r,Nat.cast_pow,Nat.cast_ofNat] using
        cell_ediam (by positivity : 0 < (2:ℕ)^m) i.val))
    (Eventually.of_forall (fun m ↦ occupied_cover (by positivity : 0 < (2:ℕ)^m) S))
  have hh : hausdorffMeasure (b:ℝ) S ≤ 1 := by
    refine hm.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (limsup_le_of_le ?_ ?_))
    · isBoundedDefault
    · filter_upwards [hr _ hγ,eventually_gt_atTop 0] with m he hp
      exact cell_sum_le h hp he.le
  exact ENNReal.one_lt_top.not_ge (hb ▸ hh)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem BrownianMesh.ae_dimH_upper (hB : BrownianMesh X μ B) :
    ∀ᵐ f : WalkPath d ∂(B : Measure (WalkPath d)), ∀ S : Set (↥unitInterval),
      MonotoneOn f S → dimH S ≤ ENNReal.ofReal (gamma B) := by
  have hu : RateUpper (a B) (gamma B) := fun _ hc ↦ hB.exponent.eventually_lt_const hc
  have he := ae_geometric_upper (Z := fun n ↦ count (2^n))
    (fun n ↦ hB.cell_geometric (by positivity)) (a_ge_one B)
    (fun _ f ↦ count_pos (by positivity) f) hu
  filter_upwards [he] with f hf
  exact fun _ h ↦ dimH_le_of_cell_rate h hf

#print axioms BrownianMesh.ae_dimH_upper
end
end KiwiLean.P5d
