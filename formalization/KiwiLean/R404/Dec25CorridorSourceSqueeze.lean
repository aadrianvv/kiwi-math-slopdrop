import KiwiLean.R404.Dec25CorridorMovingRoom
import KiwiLean.R404.Dec25CorridorSimilarityBag

/-! A genuinely varying polygonal leaf can be tested using only ordinary
fixed-domain CCK convergence on the one common critical coupling plus
the two one-domain similarity laws. All other leaves may overlap it.
Exact score threshold regularity is asked only in the reference room. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal Topology Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem probability_of_coupled_errors (μ : Measure Ω) [IsFiniteMeasure μ] {A : ℕ→Set Ω} {B : Set Ω}
    (good : Tendsto (fun n=>μ.real (errors (A n) B)) atTop (𝓝 0)) :
    Tendsto (fun n=>μ.real (A n)) atTop (𝓝 (μ.real B)) := by
  apply (tendsto_iff_dist_tendsto_zero).mpr
  apply squeeze_zero (fun _=>dist_nonneg) _ good
  intro n
  rw [Real.dist_eq,abs_le]
  have first : μ.real (A n) ≤ μ.real B + μ.real (errors (A n) B) := by
    refine (measureReal_mono (s₂:=B ∪ errors (A n) B) ?_).trans (measureReal_union_le ..)
    intro x h
    by_cases bx:x∈B
    · exact .inl bx
    · exact .inr (.inl ⟨h,bx⟩)
  have last : μ.real B ≤ μ.real (A n) + μ.real (errors (A n) B) := by
    refine (measureReal_mono (s₂:=A n ∪ errors (A n) B) ?_).trans (measureReal_union_le ..)
    intro x h
    by_cases bx:x∈A n
    · exact .inl bx
    · exact .inr (.inr ⟨h,bx⟩)
  exact ⟨by linarith only [last],by linarith only [first]⟩

theorem squeeze_from_source_laws (μ : Measure Ω) [IsFiniteMeasure μ] (A A₀ : ℕ→Set Ω)
    (c:E) (K:Ω→Compacts (NonemptyCompacts E)) (F:Compacts (NonemptyCompacts E)→ℝ) (cf:Continuous F) (r:ℝ)
    (clean:∀ᵐx ∂μ,F (K x)≠r) (mt:MeasurableSet {x|F (K x)<r})
    (ref:Tendsto (fun n=>μ.real (errors (A₀ n) {x|F (K x)<r})) atTop (𝓝 0))
    (L U : ℕ→ℕ→Set Ω) (s t a b : ℕ→ℝ)
    (hs:Tendsto s atTop (𝓝 1)) (ht:Tendsto t atTop (𝓝 1))
    (ha:Tendsto a atTop (𝓝 r)) (hb:Tendsto b atTop (𝓝 r))
    (ml:∀m,MeasurableSet {x|F (imageBag c (s m) (K x))< a m})
    (mu:∀m,MeasurableSet {x|F (imageBag c (t m) (K x))< b m})
    (low:∀m,Tendsto (fun n=>μ.real (L m n)) atTop (𝓝 (μ.real {x|F (imageBag c (s m) (K x))<a m})))
    (high:∀m,Tendsto (fun n=>μ.real (U m n)) atTop (𝓝 (μ.real {x|F (imageBag c (t m) (K x))<b m})))
    (fit:∀m,∀ᶠ n in atTop,MeasurableSet (L m n) ∧ L m n ⊆ A n ∧ L m n ⊆ A₀ n ∧ A n ⊆ U m n ∧ A₀ n ⊆ U m n) :
    Tendsto (fun n=>μ.real (errors (A n) {x|F (K x)<r})) atTop (𝓝 0) := by
  apply moving_room μ A A₀ _ ref
  intro ε pos
  have lo:=similarity_probability μ c K F cf s a r hs ha ml mt clean
  have hi:=similarity_probability μ c K F cf t b r ht hb mu mt clean
  obtain ⟨m,small⟩:=( (hi.sub lo).eventually_lt_const (show μ.real {x|F (K x)<r}-μ.real {x|F (K x)<r}<ε by linarith)).exists
  exact ⟨L m,U m,_,_,small,low m,high m,fit m⟩

#print axioms probability_of_coupled_errors
#print axioms squeeze_from_source_laws
end KiwiLean.R404.GPSRoom
end
