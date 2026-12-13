module

public import KiwiLean.P5a.Mean

/-! Fair increments, word probabilities and symmetry of the entire path. -/
@[expose] public section
namespace KiwiLean.P5a

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The simple symmetric walk is specified by its increment sequence. -/
structure SimpleWalk (X : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop extends IID X μ where
  up : μ.real {ω | X 0 ω = 1} = 1 / 2
  down : μ.real {ω | X 0 ω = -1} = 1 / 2

/-- Event that the increments start with the given word. -/
def cylinder (l : List ℝ) (X : ℕ → Ω → ℝ) : Set Ω :=
  {ω | (List.range l.length).map (sample X ω) = l}

namespace SimpleWalk

private def wordEvent (l : List ℝ) : Set (ℕ → ℝ) :=
  {x | (List.range l.length).map x = l}

private theorem wordEvent_cons (z : ℝ) (l : List ℝ) :
    wordEvent (z :: l) = {x | x 0 = z} ∩ shift 1 ⁻¹' wordEvent l := by
  ext x
  have he : x ∘ Nat.succ = shift 1 x := by
    funext i
    simp [shift, Nat.add_comm]
  simp [wordEvent, List.range_succ_eq_map, List.map_map, he]

private theorem wordEvent_meas (l : List ℝ) : MeasurableSet (wordEvent l) := by
  induction l with
  | nil => simp [wordEvent]
  | cons z l ih =>
    rw [wordEvent_cons]
    exact (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
      (ih.preimage (Measurable.of_eval fun j => measurable_pi_apply (1+j)))

theorem cylinder_meas (h : SimpleWalk X μ) (l : List ℝ) : MeasurableSet (cylinder l X) :=
  (wordEvent_meas l).preimage h.toIID.sample_meas

theorem cylinder_mass (h : SimpleWalk X μ) (l : List ℝ)
    (hl : ∀ z ∈ l, z = 1 ∨ z = -1) :
    μ.real (cylinder l X) = (1/2 : ℝ)^l.length := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  induction l with
  | nil => simp [cylinder]
  | cons z l ih =>
    change μ.real (sample X ⁻¹' wordEvent (z :: l)) = _
    rw [wordEvent_cons, Set.preimage_inter, ← Set.preimage_comp]
    have hf := h.toIID.factor (k := 1)
      (show MeasurableSet {x : ℕ → ℝ | x 0 = z} from
        measurableSet_eq_fun (measurable_pi_apply _) measurable_const) (wordEvent_meas l)
      (fun x y he => by simp only [Set.mem_ofPred_eq, he 0 (by decide)])
    have hz : μ.real (sample X ⁻¹' {x | x 0 = z}) = 1 / 2 := by
      rcases hl z List.mem_cons_self with rfl | rfl
      · exact h.up
      · exact h.down
    rw [hf, hz, List.length_cons, pow_succ']
    exact congrArg ((1 / 2 : ℝ) * ·) (ih fun t ht => hl t (List.mem_cons_of_mem _ ht))

theorem ae_sign (h : SimpleWalk X μ) : ∀ᵐ ω ∂μ, X 0 ω = 1 ∨ X 0 ω = -1 := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let A := {ω | X 0 ω = 1}
  let B := {ω | X 0 ω = -1}
  have hmA : MeasurableSet A := measurableSet_eq_fun (h.meas _) measurable_const
  have hmB : MeasurableSet B := measurableSet_eq_fun (h.meas _) measurable_const
  have hd : Disjoint A B := Set.disjoint_left.mpr fun ω ha hb => by
    have he := (show X 0 ω = 1 from ha).symm.trans (show X 0 ω = -1 from hb)
    norm_num at he
  rw [ae_iff]
  change μ ((A ∪ B)ᶜ) = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [measureReal_compl (hmA.union hmB), probReal_univ, measureReal_union hd hmB,
    show μ.real A = 1/2 from h.up, show μ.real B = 1/2 from h.down]
  norm_num

/-- A fair increment has the same law as its negative. -/
theorem symmetric (h : SimpleWalk X μ) : IdentDistrib (X 0) (-X 0) μ μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hneg : Measurable (-X 0) := (h.meas 0).neg
  refine ⟨(h.meas 0).aemeasurable, hneg.aemeasurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (h.meas _) hs, Measure.map_apply hneg hs]
  have he : μ {ω | X 0 ω = 1} = μ {ω | X 0 ω = -1} :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h.up.trans h.down.symm)
  by_cases h₁ : (1 : ℝ) ∈ s <;> by_cases h₂ : (-1 : ℝ) ∈ s
  · apply measure_congr
    filter_upwards [h.ae_sign] with ω hω
    exact propext (by rcases hω with hω | hω <;> simp [hω, h₁, h₂])
  · refine Eq.trans (measure_congr ?_) (Eq.trans he (measure_congr ?_)) <;>
      filter_upwards [h.ae_sign] with ω hω <;>
      exact propext (by rcases hω with hω | hω <;> norm_num [hω, h₁, h₂])
  · refine Eq.trans (measure_congr ?_) (Eq.trans he.symm (measure_congr ?_)) <;>
      filter_upwards [h.ae_sign] with ω hω <;>
      exact propext (by rcases hω with hω | hω <;> norm_num [hω, h₁, h₂])
  · apply measure_congr
    filter_upwards [h.ae_sign] with ω hω
    exact propext (by rcases hω with hω | hω <;> simp [hω, h₁, h₂])

theorem sample_symmetric (h : SimpleWalk X μ) :
    IdentDistrib (sample X) (fun ω => -sample X ω) μ μ := by
  have hneg (i : ℕ) : IdentDistrib (X i) (-X i) μ μ :=
    ((h.law i 0).trans h.symmetric).trans ((h.law 0 i).comp measurable_neg)
  exact IdentDistrib.pi (Y := fun i => -X i) hneg h.indep
    (h.indep.comp (fun _ => Neg.neg) (fun _ => measurable_neg))

/-- The two signs contribute identical expected scores. -/
theorem integral_pair (h : SimpleWalk X μ) (n : ℕ) :
    Integrable (fun ω => (lis n (sample X ω) : ℝ) + lis n (-sample X ω)) μ ∧
    (∫ ω, (lis n (sample X ω) : ℝ) + lis n (-sample X ω) ∂μ) = 2 * meanLis X μ n := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let F := fun x => (lis n x : ℝ)
  have he := h.sample_symmetric.comp (show Measurable F from
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_lis n))
  have hf : Integrable (F ∘ sample X) μ := h.toIID.integrable_lis n
  have hg := he.integrable_snd hf
  exact ⟨hf.add hg, (integral_add hf hg).trans (by rw [← he.integral_eq, two_mul]; rfl)⟩

end SimpleWalk
end KiwiLean.P5a
