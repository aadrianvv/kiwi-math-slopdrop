import KiwiLean.R404.FiniteBernoulliHarris
import KiwiLean.R404.TriangularHiddenMasks
import Mathlib.Probability.Independence.Integration

/-! R404 §8: finite-coordinate Harris and product identities on the
actual infinite triangular-lattice coloring law. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical Topology ProbabilityTheory

namespace KiwiLean.R404.Triangular

def ReadsSites {Z : Sort*} (S : Finset Site) (f : Config → Z) : Prop :=
  ∀ ⦃ω ω' : Config⦄, Set.EqOn ω ω' (↑S : Set Site) → f ω = f ω'

abbrev EventReads (S : Finset Site) (E : Set Config) : Prop :=
  ReadsSites S (fun ω => ω ∈ E)

def readSites (S : Finset Site) (ω : Config) : S → Bool := fun x => ω x.val

def extendSites (S : Finset Site) (z : S → Bool) : Config :=
  fun x => if h : x ∈ S then z ⟨x,h⟩ else false

theorem eqOn_extend_readSites (S : Finset Site) (ω : Config) :
    Set.EqOn ω (extendSites S (readSites S ω)) (↑S : Set Site) := by
  intro x hx
  simp [extendSites,readSites,show x ∈ S from hx]

theorem ReadsSites.factor {Z : Sort*} {S : Finset Site} {f : Config → Z} (h : ReadsSites S f) :
    f = (f ∘ extendSites S) ∘ readSites S :=
  funext fun ω => h (eqOn_extend_readSites S ω)

theorem ReadsSites.mono {Z : Sort*} {S T : Finset Site} {f : Config → Z}
    (h : ReadsSites S f) (hST : S ⊆ T) : ReadsSites T f := by
  intro ω ω' e
  exact h (e.mono hST)

theorem measurable_readSites (S : Finset Site) : Measurable (readSites S) :=
  Measurable.of_eval fun x => measurable_pi_apply x.val

theorem ReadsSites.measurable {Z : Type*} [MeasurableSpace Z] {S : Finset Site} {f : Config → Z}
    (h : ReadsSites S f) : Measurable f := by
  rw [h.factor]
  exact (measurable_of_countable _).comp (measurable_readSites S)

theorem EventReads.compl {S : Finset Site} {E : Set Config} (h : EventReads S E) :
    EventReads S Eᶜ := by
  intro x y he
  exact congrArg Not (h he)

theorem EventReads.inter {S T : Finset Site} {E D : Set Config}
    (hE : EventReads S E) (hD : EventReads T D) : EventReads (S ∪ T) (E ∩ D) := by
  intro a b hab
  exact congrArg₂ And (hE (hab.mono Finset.subset_union_left))
    (hD (hab.mono Finset.subset_union_right))

theorem EventReads.union {S T : Finset Site} {E D : Set Config}
    (hE : EventReads S E) (hD : EventReads T D) : EventReads (S ∪ T) (E ∪ D) := by
  intro a b hab
  exact congrArg₂ Or (hE (hab.mono Finset.subset_union_left))
    (hD (hab.mono Finset.subset_union_right))

theorem EventReads.indicator_const {S : Finset Site} {E : Set Config}
    (hE : EventReads S E) (c : ℝ) : ReadsSites S (E.indicator (fun _ => c)) := by
  intro a b hab
  have H := Iff.of_eq (hE hab)
  by_cases h : a ∈ E
  · rw [indicator_of_mem h,indicator_of_mem (H.mp h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (fun hb => h (H.mpr hb))]

theorem EventReads.indicator {S T : Finset Site} {E : Set Config} {f : Config → ℝ}
    (hE : EventReads S E) (hf : ReadsSites T f) :
    ReadsSites (S ∪ T) (E.indicator f) := by
  intro a b hab
  have H := Iff.of_eq (hE (hab.mono Finset.subset_union_left))
  by_cases h : a ∈ E
  · rw [indicator_of_mem h,indicator_of_mem (H.mp h)]
    exact hf (hab.mono Finset.subset_union_right)
  · rw [indicator_of_notMem h,indicator_of_notMem (fun hb => h (H.mpr hb))]

theorem EventReads.measurableSet {S : Finset Site} {E : Set Config} (hE : EventReads S E) :
    MeasurableSet E := by
  have eq : E = (readSites S) ⁻¹' ((extendSites S) ⁻¹' E) := by
    ext ω
    exact Iff.of_eq (hE (eqOn_extend_readSites S ω))
  rw [eq]
  exact (Set.to_countable _).measurableSet.preimage (measurable_readSites S)

theorem siteLaw_real_eq_finiteColorLaw {S : Finset Site} {E : Set Config} (hE : EventReads S E)
    (p : Set.Icc (0:ℝ) 1) :
    (siteLaw p).real E = (finiteColorLaw p).real ((extendSites S) ⁻¹' E) := by
  let T := (extendSites S) ⁻¹' E
  have eq : E = readSites S ⁻¹' T := by
    ext ω; exact Iff.of_eq (hE (eqOn_extend_readSites S ω))
  have hm : MeasurePreserving (readSites S) (siteLaw p) (finiteColorLaw p) :=
    ⟨measurable_readSites S,Measure.infinitePi_map_restrict' _⟩
  change (siteLaw p).real E = (finiteColorLaw p).real T
  calc
    _ = (siteLaw p).real (readSites S ⁻¹' T) := congrArg (siteLaw p).real eq
    _ = _ := by rw [← map_measureReal_apply hm.measurable (Set.to_countable T).measurableSet,hm.map_eq]

theorem colorBelow_extendSites (S : Finset Site) {a b : S → Bool} (h : colorBelow a b) :
    colorBelow (extendSites S a) (extendSites S b) := by
  intro x hx
  by_cases hS : x ∈ S
  · simpa only [extendSites,dite_eq_left hS] using
      h ⟨x,hS⟩ (by simpa only [extendSites,dite_eq_left hS] using hx)
  · exfalso
    simp [extendSites,dite_eq_right hS] at hx

theorem siteLaw_harris_increasing (p : Set.Icc (0:ℝ) 1) {S T : Finset Site} {A B : Set Config}
    (hA : EventReads S A) (hB : EventReads T B)
    (iA : IncreasingColors A) (iB : IncreasingColors B) :
    (siteLaw p).real A * (siteLaw p).real B ≤ (siteLaw p).real (A ∩ B) := by
  rw [siteLaw_real_eq_finiteColorLaw (hA.mono Finset.subset_union_left : EventReads (S∪T) A) p,
    siteLaw_real_eq_finiteColorLaw (hB.mono Finset.subset_union_right : EventReads (S∪T) B) p,
    siteLaw_real_eq_finiteColorLaw (hA.inter hB) p]
  exact finiteColorLaw_harris p
    (fun _ _ h hC => iA h (colorBelow_extendSites _ hC))
    (fun _ _ h hC => iB h (colorBelow_extendSites _ hC))

private theorem downward_compl_increasing {A : Set Config} (h : DownwardColors A) :
    IncreasingColors Aᶜ := fun _ _ hB hC hA => hB (h hA hC)

theorem siteLaw_harris_decreasing (p : Set.Icc (0:ℝ) 1) {S T : Finset Site} {A B : Set Config}
    (hA : EventReads S A) (hB : EventReads T B)
    (dA : DownwardColors A) (dB : DownwardColors B) :
    (siteLaw p).real A * (siteLaw p).real B ≤ (siteLaw p).real (A ∩ B) := by
  have h := siteLaw_harris_increasing p hA.compl hB.compl
    (downward_compl_increasing dA) (downward_compl_increasing dB)
  rw [← compl_union,measureReal_compl hA.measurableSet,measureReal_compl hB.measurableSet,
    measureReal_compl (hA.measurableSet.union hB.measurableSet)] at h
  have H := measureReal_union_add_inter (μ := siteLaw p) (s := A) hB.measurableSet
  simp only [probReal_univ] at h
  nlinarith

theorem siteLaw_indepFun_reads {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (p : Set.Icc (0:ℝ) 1) {S T : Finset Site} (hST : Disjoint S T)
    {f : Config → Z} {g : Config → W} (hf : ReadsSites S f) (hg : ReadsSites T g) :
    IndepFun f g (siteLaw p) := by
  rw [hf.factor,hg.factor]
  exact ((independent_site_bits p).indepFun_finset S T hST
    (fun x => measurable_pi_apply x)).comp (measurable_of_countable _) (measurable_of_countable _)

theorem siteLaw_setIntegral_mul_of_disjoint_reads
    (p : Set.Icc (0:ℝ) 1) {S T : Finset Site} (hST : Disjoint S T)
    {E : Set Config} {f : Config → ℝ} (hE : EventReads S E) (hf : ReadsSites T f) :
    (∫ ω in E, f ω ∂siteLaw p) = (siteLaw p).real E * ∫ ω, f ω ∂siteLaw p := by
  have hE1 := hE.indicator_const 1
  have hI := (siteLaw_indepFun_reads p hST hE1 hf).integral_fun_mul_eq_mul_integral
    hE1.measurable.aestronglyMeasurable hf.measurable.aestronglyMeasurable
  have eq : E.indicator f = fun ω => E.indicator (fun _ => (1:ℝ)) ω * f ω := by
    funext ω
    by_cases h : ω ∈ E <;> simp [h]
  have H : (∫ x, E.indicator (fun _ => (1:ℝ)) x ∂siteLaw p) = (siteLaw p).real E :=
    integral_indicator_one hE.measurableSet
  rw [← integral_indicator hE.measurableSet,eq,hI,H]

theorem siteLaw_multiply_of_disjoint_events
    (p : Set.Icc (0:ℝ) 1) {S T : Finset Site} (hST : Disjoint S T)
    {A B : Set Config} (hA : EventReads S A) (hB : EventReads T B) :
    (siteLaw p).real (A ∩ B) = (siteLaw p).real A * (siteLaw p).real B := by
  have h := siteLaw_setIntegral_mul_of_disjoint_reads p hST hA (hB.indicator_const 1)
  have H₁ : (∫ x, (A ∩ B).indicator (fun _ => (1:ℝ)) x ∂siteLaw p) = (siteLaw p).real (A ∩ B) :=
    integral_indicator_one (hA.measurableSet.inter hB.measurableSet)
  have H₂ : (∫ x, B.indicator (fun _ => (1:ℝ)) x ∂siteLaw p) = (siteLaw p).real B :=
    integral_indicator_one hB.measurableSet
  rwa [← integral_indicator hA.measurableSet,Set.indicator_indicator,H₁,H₂] at h

#print axioms siteLaw_harris_increasing
#print axioms siteLaw_harris_decreasing
#print axioms siteLaw_setIntegral_mul_of_disjoint_reads

end KiwiLean.R404.Triangular

