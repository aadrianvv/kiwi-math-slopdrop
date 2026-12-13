import KiwiLean.P5e.ConeWord
import KiwiLean.P5e.ConeDual

/-! The weak cell optimum for a closed set of allowed differences.
The witnesses are joint time choices, not pairwise projections. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory Filter Finset KiwiLean.P5d
open scoped Classical Topology
noncomputable section

variable {d N : ℕ}

def tracks (K : Set (VectorD d)) (N : ℕ) (f : WalkPath d) (s : Finset ℕ) (u : ℕ → ↥unitInterval) : Prop :=
  (∀ i ∈ s, u i ∈ cell N i) ∧
  ∀ i ∈ s, ∀ j ∈ s, i < j → Step K (f (u i)) (f (u j))

def hits (K : Set (VectorD d)) (N : ℕ) (f : WalkPath d) (s : Finset ℕ) := ∃ u, tracks K N f s u

def cells (K : Set (VectorD d)) (N : ℕ) (f : WalkPath d) := optimum (range N) (hits K N f)

theorem cells_attained (K : Set (VectorD d)) (N : ℕ) (f : WalkPath d) :
    ∃ s : Finset ℕ, s ⊆ range N ∧ hits K N f s ∧ s.card = cells K N f := by
  apply optimum_attained
  exact ⟨fun _ ↦ 0,by simp [tracks]⟩

theorem cells_le (K : Set (VectorD d)) (N : ℕ) (f : WalkPath d) : cells K N f ≤ N :=
  (optimum_le _ _).trans_eq (card_range N)

theorem cells_pos (K : Set (VectorD d)) (hN : 0 < N) (f : WalkPath d) : 0 < cells K N f := by
  have hs : ({0} : Finset ℕ) ⊆ range N := singleton_subset_iff.mpr (mem_range.mpr hN)
  have hh : hits K N f {0} := ⟨fun _ ↦ 0,by simp [tracks,cell]⟩
  exact (show 0 < ({0} : Finset ℕ).card by simp).trans_le (le_optimum hs hh)

private theorem closed_all {X : Type} [TopologicalSpace X] {I : Sort*}
    {P : X → I → Prop} (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

variable {K : Set (VectorD d)} (hk : IsClosed K)
include hk

theorem tracks_closed (N : ℕ) (s : Finset ℕ) :
    IsClosed {p : WalkPath d × (ℕ → ↥unitInterval) | tracks K N p.1 s p.2} := by
  let X := WalkPath d × (ℕ → ↥unitInterval)
  have hu (i : ℕ) : Continuous (fun p : X ↦ p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hf (i : ℕ) : Continuous (fun p : X ↦ p.1 (p.2 i)) :=
    continuous_fst.eval (hu i)
  change IsClosed ({p : X | ∀ i ∈ s, p.2 i ∈ cell N i} ∩
    {p : X | ∀ i ∈ s, ∀ j ∈ s, i < j → Step K (p.1 (p.2 i)) (p.1 (p.2 j))})
  apply IsClosed.inter
  · exact closed_all (fun i ↦ closed_all (fun _ ↦ (cell_closed N i).preimage (hu i)))
  · apply closed_all
    intro i
    apply closed_all
    intro _
    apply closed_all
    intro j
    apply closed_all
    intro _
    apply closed_all
    intro _
    exact hk.preimage ((hf j).sub (hf i))

/-- Project one compact witness space, not separate pairwise projections. -/
theorem hits_closed (N : ℕ) (s : Finset ℕ) :
    IsClosed {f : WalkPath d | hits K N f s} := by
  let T := {p : WalkPath d × (ℕ → ↥unitInterval) | tracks K N p.1 s p.2}
  have he : {f : WalkPath d | hits K N f s} = Prod.fst '' T := by
    ext f
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(f,u),hu,rfl⟩
    · rintro ⟨⟨g,u⟩,hu,rfl⟩
      exact ⟨u,hu⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace T (tracks_closed hk N s)

theorem cells_closed (N r : ℕ) : IsClosed {f : WalkPath d | r ≤ cells K N f} := by
  let U := (range N).powerset.filter (fun s ↦ r ≤ s.card)
  have he : {f : WalkPath d | r ≤ cells K N f} =
      ⋃ s ∈ U, {f | hits K N f s} := by
    ext f
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
    constructor
    · intro hr
      obtain ⟨s,hs,hh,he⟩ := cells_attained K N f
      exact ⟨s,mem_filter.mpr ⟨mem_powerset.mpr hs,he.symm ▸ hr⟩,hh⟩
    · rintro ⟨s,hs,hh⟩
      obtain ⟨hu,hr⟩ := mem_filter.mp hs
      exact hr.trans (le_optimum (mem_powerset.mp hu) hh)
  rw [he]
  exact isClosed_biUnion_finset (fun s _ ↦ hits_closed hk N s)

theorem cells_usc (N : ℕ) : UpperSemicontinuous (cells K N) :=
  upperSemicontinuous_iff_isClosed_preimage.mpr (fun r ↦ cells_closed hk N r)

theorem cells_measurable (N : ℕ) : Measurable (cells K N) :=
  (cells_usc hk N).measurable

omit hk

def cellAvg (K : Set (VectorD d)) (N : ℕ) (B : ProbabilityMeasure (WalkPath d)) :=
  ∫ f, (cells K N f:ℝ) ∂(B : Measure (WalkPath d))

def moment (K : Set (VectorD d)) (N : ℕ) (B : ProbabilityMeasure (WalkPath d)) :=
  ∫ f, (cells K N f:ℝ)^2 ∂(B : Measure (WalkPath d))

def avg (K : Set (VectorD d)) (B : ProbabilityMeasure (WalkPath d)) (m : ℕ) :=
  cellAvg K (2^m) B

def exponent (K : Set (VectorD d)) (B : ProbabilityMeasure (WalkPath d)) := rateInf (avg K B)

include hk

theorem cells_int (N : ℕ) (μ : Measure (WalkPath d)) [IsFiniteMeasure μ] :
    Integrable (fun f ↦ (cells K N f:ℝ)) μ :=
  count_integrable _ (cells_le K N) (fun j ↦ (cells_closed hk N j).measurableSet)

theorem square_int (N : ℕ) (μ : Measure (WalkPath d)) [IsFiniteMeasure μ] :
    Integrable (fun f ↦ (cells K N f:ℝ)^2) μ :=
  integrable_layers (φ := fun k ↦ (k:ℝ)^2) μ (cells_le K N)
    (fun r ↦ (cells_closed hk N r).measurableSet) (by norm_num)

theorem moment_upper (N : ℕ) {μ : ProbabilityMeasure (WalkPath d)}
    {ν : ℕ → ProbabilityMeasure (WalkPath d)} (hν : Tendsto ν atTop (𝓝 μ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, moment K N (ν n) ≤ moment K N μ + ε :=
  eventual_layers_upper (φ := fun k ↦ (k:ℝ)^2) hν (cells_le K N) (cells_closed hk N)
    (by norm_num) (fun _ _ h ↦ pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h) _)

theorem mean_one (B : ProbabilityMeasure (WalkPath d)) (hN : 0 < N) : 1 ≤ cellAvg K N B :=
  one_le_countMean (cells_pos K hN) (cells_int hk N _)

theorem avg_one (B : ProbabilityMeasure (WalkPath d)) (m : ℕ) : 1 ≤ avg K B m :=
  mean_one hk B (by positivity)

theorem exponent_nonneg (B : ProbabilityMeasure (WalkPath d)) : 0 ≤ exponent K B :=
  rateInf_nonneg (avg_one hk B)

#print axioms cells_measurable
#print axioms moment_upper
#print axioms exponent_nonneg
end
end KiwiLean.P5e.KOrder