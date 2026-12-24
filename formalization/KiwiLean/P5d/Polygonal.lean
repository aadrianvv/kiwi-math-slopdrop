import KiwiLean.P5d.DiscreteBlocks
import KiwiLean.P5d.CellMoment

/-! The polygonal walk as a continuous random path, not an interpolation
oracle. It includes the value at time one, although the discrete LIS
uses only the first n observations starting at zero. -/
namespace KiwiLean.P5d
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section

variable {d n j : ℕ}

def ramp (n i : ℕ) (u : ↥unitInterval) : ℝ :=
  min 1 (max 0 ((n:ℝ)*(u:ℝ)-i))

def polygonal (n : ℕ) (x : ℕ → VectorD d) : WalkPath d where
  toFun u := (Real.sqrt n)⁻¹ • ∑ i ∈ range n, ramp n i u • x i
  continuous_toFun := by unfold ramp; fun_prop

theorem node_value (x : ℕ → VectorD d) (hj : j ≤ n) {u : ↥unitInterval}
    (hu : (n:ℝ)*(u:ℝ) = j) :
    polygonal n x u = (Real.sqrt n)⁻¹ • walk x j := by
  change (Real.sqrt n)⁻¹ • (∑ i ∈ range n, ramp n i u • x i) =
    (Real.sqrt n)⁻¹ • (∑ i ∈ range j, x i)
  apply congrArg ((Real.sqrt n)⁻¹ • ·)
  calc
    _ = ∑ i ∈ range j, ramp n i u • x i := by
      refine (sum_subset (range_mono hj) ?_).symm
      intro i _ hi
      have hji : (j:ℝ) ≤ i := Nat.cast_le.mpr (le_of_not_gt (fun h ↦ hi (mem_range.mpr h)))
      rw [ramp,hu,max_eq_left (sub_nonpos.mpr hji),min_eq_right zero_le_one,zero_smul]
    _ = ∑ i ∈ range j, x i := by
      apply sum_congr rfl
      intro i hi
      have hij : (i:ℝ)+1 ≤ (j:ℝ) := by
        exact_mod_cast (show i+1 ≤ j from mem_range.mp hi)
      have hh : (1:ℝ) ≤ (j:ℝ)-i := by linarith
      rw [ramp,hu,min_eq_left (hh.trans (le_max_right _ _)),one_smul]

theorem polygonal_samples (n : ℕ) (x : ℕ → VectorD d) :
    Samples n (walk x) (polygonal n x) (Real.sqrt n)⁻¹ := by
  intro i hi
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_le i |>.trans_lt hi)
  let t : ↥unitInterval := ⟨(i:ℝ)/n,unitInterval.div_mem (Nat.cast_nonneg i) hn.le (Nat.cast_le.mpr hi.le)⟩
  have ht : (n:ℝ)*(t:ℝ) = i := mul_div_cancel₀ _ hn.ne'
  exact ⟨t,ht,node_value x hi.le ht⟩

theorem polygonal_weak_bound (k m : ℕ) (x : ℕ → VectorD d) :
    weakLis (2^(k+m)) x ≤
      dyadic k (polygonal (2^(k+m)) x) * blockMax (· ≤ ·) (2^k) (2^m) (walk x) :=
  dyadic_walk_bound k m (by positivity) (polygonal_samples _ _)

theorem polygonal_measurable (n : ℕ) : Measurable (polygonal (d := d) n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  change Measurable (fun x : ℕ → VectorD d ↦ (Real.sqrt n)⁻¹ •
    ∑ i ∈ range n, ramp n i u • x i)
  fun_prop

variable {Ω : Type} [MeasurableSpace Ω]

def pathLaw (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d) (n : ℕ) :=
  P.map (polygonal n ∘ X)

theorem pathLaw_second (P : ProbabilityMeasure Ω) {X : Ω → ℕ → VectorD d}
    (hX : Measurable X) (N n : ℕ) :
    cellSecond N (pathLaw P X n) =
      ∫ ω, (count N (polygonal n (X ω)):ℝ)^2 ∂(P : Measure Ω) := by
  have hm := (polygonal_measurable n).comp hX
  exact integral_map hm.aemeasurable
    (count_sq_integrable N ((P : Measure Ω).map (polygonal n ∘ X))).aestronglyMeasurable

/-- Fixed-window consequence of a weak limit of the actual polygonal laws.
No continuity of the maximizer or measurable choice of witnesses occurs. -/
theorem polygonal_second_upper (P : ProbabilityMeasure Ω) {X : Ω → ℕ → VectorD d}
    (hX : Measurable X) {B : ProbabilityMeasure (WalkPath d)}
    (hweak : Tendsto (pathLaw P X) atTop (𝓝 B)) (N : ℕ) :
    limsup (fun n ↦ ∫ ω, (count N (polygonal n (X ω)):ℝ)^2 ∂(P : Measure Ω))
      atTop ≤ cellSecond N B := by
  simpa only [pathLaw_second P hX] using limsup_cellSecond N hweak

#print axioms polygonal_weak_bound
#print axioms polygonal_measurable
#print axioms polygonal_second_upper
end
end KiwiLean.P5d
