import KiwiLean.R404.TriangularWiredCircuitConditionalLaws
import KiwiLean.R404.TriangularArmIndependence

/-! R404 PROOF §3: the actual common reference submeasure for two
interior search circuits. Reaching the far target from inside a
circuit forces a wired exterior continuation regardless of that
circuit's own colors. Conversely, after the last visit to a forced
circuit site, the remaining path starts in a slightly larger box
and uses ordinary open bits. This exposes exactly the ordinary
fixed-factor arm ratio needed for the overlap, not an assumption
about the coupling itself. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def readWithin {S T : Set Site} (h : S ⊆ T) (b : T → Bool) : S → Bool :=
  fun x => b ⟨x.val,h x.property⟩

theorem measurable_readWithin {S T : Set Site} (h : S ⊆ T) : Measurable (readWithin h) :=
  Measurable.of_eval fun x => measurable_pi_apply (⟨x.val,h x.property⟩ : T)

/-- After the last forced site of a walk, the ordinary segment starts
at an actual open nearest neighbor of the forced set. -/
theorem Walk.after_last_forced {U V B : Set Site} {x y : Site} (h : Walk (V ∪ U) x y)
    (hx : x ∈ V) (hy : y ∉ V) (hB : ∀ ⦃a b⦄, a ∈ V → adjacent a b → b ∈ B) :
    ∃ z ∈ B, Walk U z y := by
  obtain ⟨_,hw⟩ := h
  induction hw with
  | refl => exact (hy hx).elim
  | @tail a b _ he ih =>
    have hb : b ∈ U := he.2.resolve_left hy
    by_cases ha : a ∈ V
    · exact ⟨b,hB ha he.1,Walk.refl hb⟩
    · obtain ⟨z,hz,hzW⟩ := ih ha
      exact ⟨z,hz,hzW.tail he.1 hb⟩

namespace LatticeCycle

variable (C : LatticeCycle)

theorem openBetween_imp_exteriorContinuation {c : Site} {A F : Set Site}
    (hA : A ⊆ C.inside c) (hF : F ⊆ C.strictExterior c) {ω : Config} :
    OpenBetween ω A F → readColors (C.strictExterior c) ω ∈ C.exteriorContinuation c F := by
  rintro ⟨x,hx,y,hy,hw⟩
  have hn : y ∉ C.inside c := fun ht => hF hy (Or.inl ht)
  obtain ⟨z,hz,hzW⟩ := hw.suffix_after_last_circuit (hA hx) hn
  refine ⟨z,hz,y,hy,hzW.mono ?_⟩
  rw [exteriorWiredSites,localOpenSites_read]
  intro a ha
  by_cases h : a ∈ C.vertices
  · exact Or.inl h
  · exact Or.inr ⟨ha.1,fun h' => h'.elim ha.2 h⟩

theorem exteriorContinuation_imp_openBetween_box {c : Site} {F : Set Site} {r : ℕ}
    (hC : C.vertices ⊆ boxAround c r) (hF : F ⊆ C.strictExterior c) {ω : Config} :
    readColors (C.strictExterior c) ω ∈ C.exteriorContinuation c F →
      OpenBetween ω (boxAround c (r+1)) F := by
  rintro ⟨x,hx,y,hy,hw⟩
  have ny : y ∉ C.vertices := fun hy' => hF hy (Or.inr hy')
  have hw' : Walk (C.vertices ∪ openSites ω) x y := by
    refine hw.mono ?_
    rw [exteriorWiredSites,localOpenSites_read]
    exact union_subset_union Subset.rfl inter_subset_left
  obtain ⟨z,hz,hzW⟩ := hw'.after_last_forced hx ny (B := boxAround c (r+1))
    (fun a b ha hab => by
      change latticeDist c b ≤ r+1
      exact (latticeDist_triangle c a b).trans (Nat.add_le_add (hC ha) (adjacent_latticeDist_le_one hab)))
  exact ⟨z,hz,y,hy,hzW⟩

/-- The probability of the wired exterior continuation is no larger
than the literal ordinary annular source arm with an extra unit
buffer around the circuit. -/
theorem exteriorContinuation_measure_le_annularArm (p : Set.Icc (0 : ℝ) 1)
    {c : Site} {F : Set Site} {r : ℕ} (hC : C.vertices ⊆ boxAround c r) (hF : F ⊆ C.strictExterior c) :
    colorsOnLaw (C.strictExterior c) p (C.exteriorContinuation c F) ≤
      siteLaw p {ω | OpenBetween ω (boxAround c (r+1)) F} := by
  have h := measurePreserving_readColors (C.strictExterior c) p
  rw [← h.map_eq,Measure.map_apply h.measurable (C.measurableSet_exteriorContinuation c F)]
  exact measure_mono (fun _ hw => C.exteriorContinuation_imp_openBetween_box hC hF hw)

/-- A single reference probability law, projected to any common
strict exterior, is a genuine dominated submeasure after
multiplication by the usual arm-comparison constant. This works
for arbitrary measurable future tests, not only individual trial
contour labels. -/
theorem reference_exterior_submeasure_of_annularArm_ratio
    (p : Set.Icc (0 : ℝ) 1) {c : Site} {A F S : Set Site} {r : ℕ}
    (hC : C.vertices ⊆ boxAround c r) (hA : A ⊆ C.inside c) (hF : F ⊆ C.strictExterior c)
    (hS : S ⊆ C.strictExterior c) {K : ℝ≥0}
    (hRatio : siteLaw p {ω | OpenBetween ω (boxAround c (r+1)) F} ≤
      (K : ℝ≥0∞) * siteLaw p {ω | OpenBetween ω A F}) :
    (K : ℝ≥0∞)⁻¹ • Measure.map (readColors S) ((siteLaw p)[|{ω | OpenBetween ω A F}]) ≤
      Measure.map (readWithin hS) ((colorsOnLaw (C.strictExterior c) p)[|C.exteriorContinuation c F]) := by
  let μ := siteLaw p
  let ν := colorsOnLaw (C.strictExterior c) p
  let T := C.exteriorContinuation c F
  let U := {ω | OpenBetween ω A F}
  have hμ : MeasurableSet U := measurableSet_openBetween _ _
  have hν : MeasurableSet T := C.measurableSet_exteriorContinuation c F
  have hW : ν T ≤ (K : ℝ≥0∞) * μ U :=
    (C.exteriorContinuation_measure_le_annularArm p hC hF).trans hRatio
  have hm := measurePreserving_readColors (C.strictExterior c) p
  have hmS := (measurePreserving_readColors S p).measurable
  have hmR := measurable_readWithin hS
  apply Measure.le_iff.mpr
  intro D hD
  have hMap : Measure.map (readColors (C.strictExterior c)) μ = ν := hm.map_eq
  have hRaw : μ (U ∩ readColors S ⁻¹' D) ≤ ν (T ∩ readWithin hS ⁻¹' D) := by
    rw [← hMap,Measure.map_apply hm.measurable (hν.inter (hD.preimage hmR))]
    apply measure_mono
    rintro ω ⟨hU,hD'⟩
    exact ⟨C.openBetween_imp_exteriorContinuation hA hF hU,hD'⟩
  have hInv : (K : ℝ≥0∞)⁻¹ * (μ U)⁻¹ ≤ (ν T)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inr (measure_ne_top μ U)) (Or.inl ENNReal.coe_ne_top)]
    exact ENNReal.inv_le_inv' hW
  rw [Measure.smul_apply,Measure.map_apply hmS hD,Measure.map_apply hmR hD,
    cond_apply hμ,cond_apply hν,smul_eq_mul,← mul_assoc]
  exact mul_le_mul' hInv hRaw

end LatticeCycle

#print axioms Walk.after_last_forced
#print axioms LatticeCycle.reference_exterior_submeasure_of_annularArm_ratio

end KiwiLean.R404.Triangular
