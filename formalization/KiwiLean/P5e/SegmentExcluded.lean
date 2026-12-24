import KiwiLean.P5e.SegmentGrid

/-! No nontrivial segment with increasing first coordinate can be
tracked in order, even by arbitrarily accurate finite witnesses. The
bad event is bounded in outer probability, with no choice of a
measurable segment or measurable visit times required. -/
namespace KiwiLean.P5e
open Filter MeasureTheory Real Finset
open scoped Topology
noncomputable section

def bad (m : ℕ) (X : ℝ → Plane) : Prop :=
  ∃ p d : Plane, InBox m p d ∧ Approx X p d (m^4) (1/(m:ℝ)^7)

theorem eventually_box (p d : Plane) (hd : 0 < d.1) :
    ∀ᶠ m : ℕ in atTop, InBox m p d := by
  have ht : Tendsto (fun m : ℕ ↦ (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop |p.1|),ht.eventually
    (eventually_ge_atTop |p.2|),ht.eventually (eventually_ge_atTop |d.1|),
    ht.eventually (eventually_ge_atTop |d.2|),
    tendsto_inv_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with m h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,by rw [one_div]; exact h₅.le⟩

theorem Tracks.eventually_bad {x : ℝ → Plane} {p d : Plane} (ht : Tracks x p d)
    (hd : 0 < d.1) : ∀ᶠ m in atTop, bad m x := by
  filter_upwards [eventually_box p d hd,eventually_gt_atTop 0] with m hm hp
  exact ⟨p,d,hm,ht _ (by positivity) _ (by positivity)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane}
  (hX : ∀ ω, Continuous (X ω))
  (hG : ∀ N : ℕ, 0 < N → GaussianMesh (N:ℝ)⁻¹ N (sample N ∘ X) μ)

include hX hG

theorem approximation_tail :
    ∀ᶠ m : ℕ in atTop, μ.real {ω | bad m (X ω)} ≤ exp (-(m:ℝ)) := by
  filter_upwards [absorb_grid,eventually_ge_atTop 10] with m hb hm
  let U (w : Code) := {ω | Separated (cell m) (m^4) (center m w) ∧
    OrderedOpen (cell m) (m^4) (center m w) (X ω)}
  have sub : {ω | bad m (X ω)} ⊆ ⋃ w ∈ grid m, U w := by
    rintro ω ⟨p,d,hp,ht⟩
    exact Set.mem_iUnion₂.mpr ⟨encode m p d,encode_mem hp,
      encode_separated hm hp,ht.grid_hit hm⟩
  have hp : 1 ≤ m := by omega
  have hu (w : Code) : μ.real (U w) ≤ exp 1 * rate m ^ (m^4) := by
    by_cases hs : Separated (cell m) (m^4) (center m w)
    · exact (measureReal_mono (show U w ⊆ {ω | OrderedOpen (cell m) (m^4)
        (center m w) (X ω)} from fun _ h ↦ h.2) (measure_ne_top μ _)).trans
        (continuous_ordered_bound hX hG (cell_pos hp) (cell_small hp) hs)
    have he : U w = ∅ := by ext; simp [U,hs]
    rw [he,measureReal_empty]
    exact mul_nonneg (exp_pos _).le (pow_nonneg (rate_nonneg hp) _)
  refine (measureReal_mono sub (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (fun w _ ↦ hu w)).trans ?_))
  rw [sum_const,nsmul_eq_mul,grid_card]
  exact hb

theorem no_ordered_segment :
    ∀ᵐ ω ∂μ, ∀ p d : Plane, 0 < d.1 → ¬ Tracks (X ω) p d := by
  let S := {ω | ∃ p d : Plane, 0 < d.1 ∧ Tracks (X ω) p d}
  have hh : μ.real S ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht : Tendsto (fun m : ℕ ↦ exp (-(m:ℝ))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    refine eventual_bound (U := fun m ↦ {ω | bad m (X ω)}) ?_ ?_
    · rintro ω ⟨p,d,hd,hs⟩
      exact hs.eventually_bad hd
    filter_upwards [approximation_tail hX hG,ht.eventually (gt_mem_nhds hε)] with m hm he
    rw [zero_add]
    exact hm.trans he.le
  have hnull := (measureReal_eq_zero_iff (measure_ne_top μ S)).mp (le_antisymm hh measureReal_nonneg)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hw
  exact fun p d hd ht ↦ hw ⟨p,d,hd,ht⟩

#print axioms approximation_tail
#print axioms no_ordered_segment
end
end KiwiLean.P5e