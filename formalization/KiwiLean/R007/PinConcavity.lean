import KiwiLean.P4b.OrthantEnergy
import KiwiLean.P4b.GaussianGrid
/-! Genuine countably monitored Gaussian orthants are log-concave in their
entire threshold, even if the covariance matrix is singular. This avoids
pricing exponentially rare reference events by absolute errors. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b.Gauss
open scoped ENNReal Topology

private theorem finite_pl {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (cen : ∀ i, ∫ w,X w i ∂P = 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) (x y : ι → ℝ) :
    Orthant X P x ^ u * Orthant X P y ^ v ≤ Orthant X P (u • x + v • y) := by
  classical
  obtain ⟨M,_,he⟩ := gaussian_factor hX cen (fun _ _ => rfl)
  have hm : AEMeasurable (applyRows M) (normal ι) := by fun_prop
  rw [orthant_law hX.aemeasurable,he,← orthant_law hm]
  exact orthant_pl _ _ (normal_pl ι) hu hv hs x y

private theorem finset_real_limit {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (b : ι → ℝ) :
    Tendsto (fun s : Finset ι => Orthant (fun w (i:s) => X i w) P (fun i : s => b i))
      atTop (𝓝 (P.real {w | ∀ i, X i w ≤ b i})) := by
  classical
  let A (s : Finset ι) := {w | ∀ i : s, X i w ≤ b i}
  have me (s : Finset ι) : MeasurableSet (A s) := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hm i) measurable_const
  have dec : Antitone A := fun _ _ h _ hw i => hw ⟨i,h i.2⟩
  have inter : (⋂ s, A s) = {w | ∀ i, X i w ≤ b i} := by
    ext w
    rw [mem_iInter]
    exact ⟨fun h i => h {i} ⟨i,by simp⟩,fun h _ i => h i⟩
  have L := tendsto_measure_iInter_atTop (fun s => (me s).nullMeasurableSet) dec
    ⟨∅,measure_ne_top P _⟩
  rw [inter] at L
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp L

theorem countable_gaussian_pl {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hm : ∀ i, Measurable (X i)) (cen : ∀ i, ∫ w,X i w ∂P = 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) (x y : ι → ℝ) :
    (P.real {w | ∀ i, X i w ≤ x i}) ^ u * (P.real {w | ∀ i, X i w ≤ y i}) ^ v ≤
      P.real {w | ∀ i, X i w ≤ u*x i+v*y i} := by
  apply le_of_tendsto_of_tendsto
    (((finset_real_limit hm x).rpow_const (.inr hu)).mul ((finset_real_limit hm y).rpow_const (.inr hv)))
    (finset_real_limit hm _)
  apply Eventually.of_forall
  intro s
  exact finite_pl (gaussian_grid hX (fun i : s => (i:ι))) (fun i => cen i) hu hv hs
    (fun i : s => x i) (fun i : s => y i)

#print axioms countable_gaussian_pl
end KiwiLean.R007.Gaussian
