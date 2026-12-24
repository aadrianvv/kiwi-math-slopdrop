import KiwiLean.S0006.CrossoverSpan
import KiwiLean.S0006.InverseGram

/-! The exact original physical sampled-section event equals the inverse
Gram criterion, rather than a statement about externally supplied vectors. -/
namespace KiwiLean.S0006
open Set WithLp
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
set_option linter.unusedSectionVars false

theorem actual_crossover_section_iff_Q {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ × F) (hp : ∀ i, (p i).2≠0)
    (hw : LinearIndependent ℝ (fun i => radialDirection (p i).2))
    (hd : 2≤Fintype.card ι) {α : ℝ} (ha : 1/2<α) (ha1 : α<1) :
    Convex ℝ ({x : WithLp 2 (ℝ × F) | paramGauge α (axial (axis F)) x≤1} ∩
      (Submodule.span ℝ (range (fun i => toLp 2 (p i))) : Set (WithLp 2 (ℝ × F)))) ↔
      inverseGramQ (fun i => radialDirection (p i).2) (fun i => sampleSlope (p i)) ≤
        1/(2*α-1) := by
  rw [physical_samples_span_eq p hp]
  exact convex_sampled_span_iff_inverseGramQ (fun i => sampleSlope (p i))
      (fun i => radialDirection (p i).2) hw hd ha ha1

theorem actual_nearcritical_section_iff_Q {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ × F) (hp : ∀ i, (p i).2≠0)
    (hw : LinearIndependent ℝ (fun i => radialDirection (p i).2))
    (hd : 2≤Fintype.card ι) {κ : ℝ} (hκ : 0<κ)
    (n : ℕ) (hn : 0<n) (ha1 : 1/2+κ/Real.sqrt (n:ℝ)<1) :
    Convex ℝ ({x : WithLp 2 (ℝ × F) |
      paramGauge (1/2+κ/Real.sqrt (n:ℝ)) (axial (axis F)) x≤1} ∩
      (Submodule.span ℝ (range (fun i => toLp 2 (p i))) : Set (WithLp 2 (ℝ × F)))) ↔
      inverseGramQ (fun i => radialDirection (p i).2) (fun i => sampleSlope (p i)) ≤
        Real.sqrt (n:ℝ)/(2*κ) := by
  have hn' : 0<Real.sqrt (n:ℝ) := by positivity
  have ha : 1/2 < 1/2+κ/Real.sqrt (n:ℝ) := by
    linarith [div_pos hκ hn']
  rw [actual_crossover_section_iff_Q p hp hw hd ha ha1]
  have he : 1/(2*(1/2+κ/Real.sqrt (n:ℝ))-1)=Real.sqrt (n:ℝ)/(2*κ) := by
    field_simp [hn'.ne',hκ.ne']
    ring
  rw [he]

#print axioms actual_crossover_section_iff_Q
#print axioms actual_nearcritical_section_iff_Q
end KiwiLean.S0006
