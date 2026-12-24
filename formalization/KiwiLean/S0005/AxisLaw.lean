import KiwiLean.S0005.AxisBox
import KiwiLean.S0005.ScalarAngle

/-! # Borel recovery of a bounded pair from mixed powers -/
noncomputable section
namespace KiwiLean.S0005.Axis
open Set MeasureTheory Fold Metric
set_option autoImplicit false

theorem embed_mono {m n : ℕ} (le : m ≤ n) : range (embed m) ⊆ range (embed n) := by
  rintro _ ⟨μ,rfl⟩
  let f : Box m → Box n := Set.inclusion (closedBall_subset_closedBall (by exact_mod_cast le))
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  refine ⟨μ.map f,ProbabilityMeasure.toMeasure_injective ?_⟩
  simp only [embed,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_subtype_coe cf.measurable]
  rfl

theorem inverse_powers :
    ∃ D : (ℕ × ℕ → ℂ) → AxisLaw, @Measurable _ _ _ (borel AxisLaw) D ∧
      ∀ μ ∈ ⋃ n, range (embed n), D (powers μ) = μ := by
  apply decoder_of_compacts (X := AxisLaw) (Y := ℕ × ℕ → ℂ) ⟨Measure.dirac 0,inferInstance⟩
    (fun n => range (embed n)) powers
  · intro i T cl
    have co : Continuous (embed i) := ProbabilityMeasure.continuous_map continuous_subtype_val
    rw [show range (embed i) ∩ T = embed i '' (embed i ⁻¹' T) from
      (image_preimage_eq_range_inter (f := embed i) (t := T)).symm, image_image]
    exact (cl.preimage co).isCompact.image (continuous_powers i)
  intro x hx y hy eq
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  obtain ⟨μ,rfl⟩ := embed_mono (le_max_left m n) hm
  obtain ⟨ν,rfl⟩ := embed_mono (le_max_right m n) hn
  exact congrArg _ (powers_inj _ eq)

def joint (r : ℝ → ℝ) (x : ℝ → Segment) : AxisLaw := unitTime.map (fun t => (r t,(x t:ℝ)))

theorem joint_bounded {r : ℝ → ℝ} {x : ℝ → Segment}
    (m : Measurable r) (a : Measurable x) (c : ContinuousOn r (Icc 0 1)) :
    joint r x ∈ ⋃ n, range (embed n) := by
  obtain ⟨R,hR⟩ := (isCompact_Icc.image_of_continuousOn c).isBounded.subset_closedBall (0:ℝ)
  obtain ⟨n,hn⟩ := exists_nat_ge (max R 1)
  let T := Icc (0:ℝ) 1
  let u := fun t => (r t,(x t:ℝ))
  have b (t : ℝ) (ht : t ∈ T) : u t ∈ closedBall (0:ℝ × ℝ) (n:ℝ) := by
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le ?_ ?_
    · exact (mem_closedBall.mp (hR ⟨t,ht,rfl⟩)).trans (le_max_left _ _ |>.trans hn)
    change dist (x t : ℝ) 0 ≤ _
    rw [Real.dist_eq,sub_zero]
    exact (abs_le.mpr (x t).property).trans (le_max_right _ _ |>.trans hn)
  let g : ℝ → Box n := fun t => if h : t ∈ T then ⟨u t,b t h⟩ else
    ⟨0,mem_closedBall_self (Nat.cast_nonneg _)⟩
  have eq (t : ℝ) : (g t : ℝ × ℝ) = T.indicator u t := by
    unfold g
    split
    · exact (indicator_of_mem ‹_› u).symm
    exact (indicator_of_notMem ‹_› u).symm
  have mg : Measurable g := by
    have d : Measurable (fun t => (g t : ℝ × ℝ)) := by
      simp_rw [eq]
      exact (m.prodMk (measurable_subtype_coe.comp a)).indicator measurableSet_Icc
    exact d.subtype_mk
  refine mem_iUnion.mpr ⟨n,unitTime.map g,ProbabilityMeasure.toMeasure_injective ?_⟩
  simp only [embed,joint,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_subtype_coe mg]
  apply Measure.map_congr
  filter_upwards [show ∀ᵐ t ∂(unitTime : Measure ℝ), t ∈ T from
    ae_restrict_mem measurableSet_Icc] with t ht
  exact (eq t).trans (indicator_of_mem ht u)

theorem joint_powers {r : ℝ → ℝ} {x : ℝ → Segment} (mr : Measurable r) (mx : Measurable x)
    (i : ℕ × ℕ) : powers (joint r x) i =
      ∫ t in Icc (0:ℝ) 1, (r t : ℂ)^i.1 * ((x t:ℝ):ℂ)^i.2 := by
  have m : Measurable (fun t => (r t,(x t:ℝ))) := mr.prodMk (measurable_subtype_coe.comp mx)
  rw [powers,joint,ProbabilityMeasure.toMeasure_map,integral_map m.aemeasurable]
  · rfl
  apply Continuous.aestronglyMeasurable
  fun_prop

#print axioms inverse_powers
#print axioms joint_bounded
end KiwiLean.S0005.Axis
