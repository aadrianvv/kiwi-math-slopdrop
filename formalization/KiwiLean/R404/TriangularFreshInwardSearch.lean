import KiwiLean.R404.TriangularInwardCircuitSearch
import KiwiLean.R404.TriangularTrialBitRecordCoupling
import KiwiLean.R404.TriangularSharedTrialReference

/-! R404: the actual inward search retains the ordinary fresh
annular lower bound after arbitrary earlier inner bit records and
conditioning on the future arm. The product-law calculation paints
the recorded bits, applies Harris on the remaining coordinates, and
then restores the original conditional law. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

theorem readsColors_colorRecordAtom (S : Set Site) (b : S → Bool) :
    ReadsColors S (colorRecordAtom S b) := by
  intro ω ω' he
  simp only [mem_colorRecordAtom_iff]
  exact ⟨fun h x => (he x.property).symm.trans (h x),fun h x => (he x.property).trans (h x)⟩

theorem ReadsColors.inter {S T : Set Site} {E F : Set Config} (hE : ReadsColors S E)
    (hF : ReadsColors T F) : ReadsColors (S ∪ T) (E ∩ F) := by
  intro ω ω' he
  exact and_congr (hE (show Set.EqOn ω ω' S from fun _ h => he (Or.inl h)))
    (hF (show Set.EqOn ω ω' T from fun _ h => he (Or.inr h)))

private def paintKnownColors {S : Set Site} (b : S → Bool) (ω : Config) : Config :=
  fun x => if h : x ∈ S then b ⟨x,h⟩ else ω x

private theorem paintKnownColors_eq {S : Set Site} {b : S → Bool} {ω : Config}
    (h : ω ∈ colorRecordAtom S b) : paintKnownColors b ω = ω := by
  funext x
  by_cases hx : x ∈ S
  · rw [paintKnownColors,dite_eq_left hx]
    exact ((mem_colorRecordAtom_iff.mp h) ⟨x,hx⟩).symm
  · rw [paintKnownColors,dite_eq_right hx]

private theorem paintKnownColors_preserves_increasing {S : Set Site} (b : S → Bool)
    {A : Set Config} (h : IncreasingColors A) : IncreasingColors (paintKnownColors b ⁻¹' A) := by
  intro ω ω' hp he
  apply h hp
  intro x hx
  by_cases hxS : x ∈ S
  · simpa only [paintKnownColors,dite_eq_left hxS] using hx
  · simp only [paintKnownColors,dite_eq_right hxS] at hx ⊢
    exact he x hx

private theorem paintKnownColors_readsColors {S U : Set Site} (b : S → Bool)
    {A : Set Config} (hA : ReadsColors U A) : ReadsColors (U \ S) (paintKnownColors b ⁻¹' A) := by
  intro ω ω' he
  apply hA
  intro x hx
  by_cases hxS : x ∈ S
  · simp only [paintKnownColors,dite_eq_left hxS]
  · simpa only [paintKnownColors,dite_eq_right hxS] using he ⟨hx,hxS⟩

private theorem paintKnownColors_preimage_eq_of_disjoint {S V : Set Site} (b : S → Bool)
    {B : Set Config} (hB : ReadsColors V B) (hSV : Disjoint S V) :
    paintKnownColors b ⁻¹' B = B := by
  ext ω
  apply hB
  intro x hx
  have hn : x ∉ S := fun hs => Set.disjoint_left.mp hSV hs hx
  simp only [paintKnownColors,dite_eq_right hn]

theorem siteLaw_real_inter_eq_prod_disjointCylinder (p : Set.Icc (0 : ℝ) 1)
    {S T : Set Site} (hS : S.Finite) (hT : T.Finite) (hd : Disjoint S T)
    {A B : Set Config} (hA : ReadsColors S A) (hB : ReadsColors T B) :
    (siteLaw p).real (A ∩ B) = (siteLaw p).real A * (siteLaw p).real B := by
  let X : Bool → Set Site := fun i => if i then T else S
  let E : Bool → Set Config := fun i => if i then B else A
  have hf (i : Bool) : (X i).Finite := by cases i; exacts [hS,hT]
  have hr (i : Bool) : ReadsColors (X i) (E i) := by cases i; exacts [hA,hB]
  have hD : Pairwise (Disjoint on X) := by
    intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hd
    · exact hd.symm
    · exact (h rfl).elim
  have h := siteLaw_iInter_eq_prod_of_disjoint_support p X hD hf E hr
  have hEq : (⋂ i, E i) = A ∩ B := by
    ext ω
    simp [E,Bool.forall_bool]
  rw [hEq] at h
  simpa [E, mul_comm] using h

private theorem siteLaw_real_record_inter (p : Set.Icc (0 : ℝ) 1)
    {S T : Set Site} (hS : S.Finite) (hT : T.Finite)
    {A : Set Config} (hA : ReadsColors T A) (b : S → Bool) :
    (siteLaw p).real (colorRecordAtom S b ∩ A) =
      (siteLaw p).real (colorRecordAtom S b) * (siteLaw p).real (paintKnownColors b ⁻¹' A) := by
  have he : colorRecordAtom S b ∩ A = colorRecordAtom S b ∩ (paintKnownColors b ⁻¹' A) := by
    ext ω
    constructor
    · rintro ⟨hr,ha⟩
      exact ⟨hr,by change paintKnownColors b ω ∈ A; rwa [paintKnownColors_eq hr]⟩
    · rintro ⟨hr,ha⟩
      exact ⟨hr,by change paintKnownColors b ω ∈ A at ha; rwa [paintKnownColors_eq hr] at ha⟩
  rw [he]
  exact siteLaw_real_inter_eq_prod_disjointCylinder p hS (hT.subset sdiff_subset)
    (Set.disjoint_left.mpr fun _ hs ht => ht.2 hs)
    (readsColors_colorRecordAtom S b) (paintKnownColors_readsColors b hA)

/-- Fresh increasing finite events cannot be suppressed by
conditioning on a future increasing event and any fixed disjoint
earlier color record. This holds under every actual parameter p. -/
theorem fresh_increasing_search_probability (p : Set.Icc (0 : ℝ) 1)
    {S T V : Set Site} (hS : S.Finite) (hT : T.Finite) (hV : V.Finite)
    (hSV : Disjoint S V) (b : S → Bool) {A B : Set Config}
    (hA : ReadsColors T A) (hB : ReadsColors V B) (hAi : IncreasingColors A) (hBi : IncreasingColors B)
    (hPos : siteLaw p (A ∩ colorRecordAtom S b) ≠ 0) :
    (siteLaw p).real B ≤ ((siteLaw p)[|A ∩ colorRecordAtom S b]).real B := by
  let μ := siteLaw p
  let E := colorRecordAtom S b
  have hMe : MeasurableSet (A∩E) := (hA.measurableSet hT).inter (measurableSet_colorRecordAtom S b)
  have hp : 0 < μ.real (A∩E) := ENNReal.toReal_pos hPos (measure_ne_top μ _)
  have hDen : μ.real (A∩E) = μ.real E * μ.real (paintKnownColors b ⁻¹' A) := by
    rw [inter_comm A E]
    exact siteLaw_real_record_inter p hS hT hA b
  have hNum : μ.real ((A∩E)∩B) =
      μ.real E * μ.real (paintKnownColors b ⁻¹' A ∩ B) := by
    rw [show (A∩E)∩B = E∩(A∩B) by ac_rfl,
      siteLaw_real_record_inter p hS (hT.union hV) (hA.inter hB) b, preimage_inter,
      paintKnownColors_preimage_eq_of_disjoint b hB hSV]
  have hh := siteLaw_finite_harris p (hT.subset sdiff_subset) hV (paintKnownColors_readsColors b hA) hB
    (paintKnownColors_preserves_increasing b hAi) hBi
  have hC : (μ[|A∩E]).real B = μ.real ((A∩E)∩B) / μ.real (A∩E) := by
    simp only [measureReal_def,cond_apply hMe,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  change μ.real B ≤ (μ[|A∩E]).real B
  rw [hC]
  apply (le_div_iff₀ hp).mpr
  rw [hDen,hNum]
  calc
    _ = μ.real E * (μ.real (paintKnownColors b ⁻¹' A) * μ.real B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh measureReal_nonneg

theorem conditional_inwardCircuitSearch_success_lower (p : Set.Icc (0 : ℝ) 1)
    {c : Site} {u L : ℕ} (hL : 20 ≤ L) (hu : u ≤ L/4)
    {S T : Set Site} (hS : S.Finite) (hT : T.Finite) (hDis : Disjoint S (circuitTestBand c L))
    (b : S → Bool) {A : Set Config} (hA : ReadsColors T A) (hi : IncreasingColors A)
    (hP : siteLaw p (A ∩ colorRecordAtom S b) ≠ 0) :
    (siteLaw p).real (openSurroundingCircuit c L) ≤
      ((siteLaw p)[|A ∩ colorRecordAtom S b]).real {ω | ∃ C, inwardCircuitSearch c u L ω = some C} :=
  (fresh_increasing_search_probability p hS hT (finite_circuitTestBand c L) hDis b hA
    (readsColors_openSurroundingCircuit c L) hi (openSurroundingCircuit_increasing c L) hP).trans
    (measureReal_mono fun _ h => inwardCircuitSearch_isSome_of_annular_open hL hu h)

#print axioms fresh_increasing_search_probability
#print axioms conditional_inwardCircuitSearch_success_lower

end KiwiLean.R404.Triangular
