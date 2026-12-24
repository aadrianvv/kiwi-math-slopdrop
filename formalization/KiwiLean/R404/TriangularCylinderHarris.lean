import KiwiLean.R404.TriangularFreshTrialProbability
import KiwiLean.R404.TriangularHiddenMasks

/-! R404: actual finite cylindrical Harris and arbitrary finite
disjoint-block factorization for the varying triangular Bernoulli
site law. Both are proved from prior finite native results, not
invoked as published hypotheses. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def ReadsColors (S : Set Site) (E : Set Config) : Prop :=
  ∀ ⦃ω ω' : Config⦄, Set.EqOn ω ω' S → (ω ∈ E ↔ ω' ∈ E)

theorem ReadsColors.mono {S T : Set Site} {E : Set Config} (h : ReadsColors S E)
    (hST : S ⊆ T) : ReadsColors T E := by
  intro ω ω' he
  exact h (show Set.EqOn ω ω' S from fun _ hx => he (hST hx))

theorem ReadsColors.compl {S : Set Site} {E : Set Config} (h : ReadsColors S E) :
    ReadsColors S Eᶜ := by
  intro ω ω' he
  exact not_congr (h he)

theorem ReadsColors.iInter_same_support {ι : Type*} {S : Set Site} {E : ι → Set Config}
    (h : ∀ i, ReadsColors S (E i)) : ReadsColors S (⋂ i, E i) := by
  intro _ _ he
  simp only [mem_iInter]
  exact ⟨fun hh i => (h i he).mp (hh i),fun hh i => (h i he).mpr (hh i)⟩

private def extendColors (S : Set Site) (a : S → Bool) : Config :=
  fun x => if h : x ∈ S then a ⟨x,h⟩ else false

private theorem extendColors_colorBelow {S : Set Site} {a b : S → Bool} (h : colorBelow a b) :
    colorBelow (extendColors S a) (extendColors S b) := by
  intro x hx
  by_cases hxS : x ∈ S
  · simp only [extendColors,dite_eq_left hxS] at hx ⊢
    exact h _ hx
  · simp [extendColors,hxS] at hx

private theorem ReadsColors.eq_preimage {S : Set Site} {E : Set Config} (h : ReadsColors S E) :
    E = readColors S ⁻¹' (extendColors S ⁻¹' E) := by
  ext ω
  exact h (show Set.EqOn ω (extendColors S (readColors S ω)) S from fun x hx => by
    simp [extendColors,readColors,hx])

theorem ReadsColors.measurableSet {S : Set Site} {E : Set Config} (h : ReadsColors S E)
    (hS : S.Finite) : MeasurableSet E := by
  let _ : Finite S := hS.to_subtype
  rw [h.eq_preimage]
  exact (Set.to_countable _).measurableSet.preimage
    (Measurable.of_eval (fun x => measurable_pi_apply x.val))

theorem siteLaw_finite_harris (p : Set.Icc (0 : ℝ) 1) {S T : Set Site} (hS : S.Finite) (hT : T.Finite)
    {A B : Set Config} (hA : ReadsColors S A) (hB : ReadsColors T B)
    (iA : IncreasingColors A) (iB : IncreasingColors B) :
    (siteLaw p).real A * (siteLaw p).real B ≤ (siteLaw p).real (A ∩ B) := by
  let U := S ∪ T
  have ha := hA.mono (show S ⊆ U from subset_union_left)
  have hb := hB.mono (show T ⊆ U from subset_union_right)
  let _ : Fintype U := (hS.union hT).fintype
  let Φ := extendColors U
  have hmap (E : Set (U → Bool)) :
      (siteLaw p).real (readColors U ⁻¹' E) = (finiteColorLaw p).real E := by
    have hm := measurePreserving_readColors U p
    rw [← map_measureReal_apply hm.measurable (Set.to_countable _).measurableSet,hm.map_eq]
    rfl
  have hinc (E : Set Config) (he : IncreasingColors E) : IncreasingColors (Φ ⁻¹' E) :=
    fun _ _ ht hh => he ht (extendColors_colorBelow hh)
  have h := finiteColorLaw_harris p (hinc A iA) (hinc B iB)
  rw [ha.eq_preimage,hb.eq_preimage,← preimage_inter,hmap,hmap,hmap]
  exact h

theorem siteLaw_bad_of_increasing_condition (p : Set.Icc (0 : ℝ) 1) {S T : Set Site}
    (hS : S.Finite) (hT : T.Finite) {A B : Set Config}
    (hA : ReadsColors S A) (hB : ReadsColors T B) (iA : IncreasingColors A) (iB : IncreasingColors B) :
    (siteLaw p).real (A ∩ Bᶜ) ≤ (siteLaw p).real A * (siteLaw p).real Bᶜ := by
  let μ := siteLaw p
  have hmb := hB.measurableSet hT
  have hh := siteLaw_finite_harris p hS hT hA hB iA iB
  have he : (A ∩ B) ∪ (A ∩ Bᶜ) = A := by
    ext x
    by_cases h : x ∈ B <;> simp
  have hd : Disjoint (A ∩ B) (A ∩ Bᶜ) := Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
  have hu := measureReal_union (μ := μ) hd ((hA.measurableSet hS).inter hmb.compl)
  rw [he] at hu
  have hc : μ.real Bᶜ = 1 - μ.real B := by rw [measureReal_compl hmb]; simp [μ]
  change μ.real (A ∩ Bᶜ) ≤ μ.real A * μ.real Bᶜ
  rw [hc]
  linarith only [hu,hh]

/-- Every finite family of events reading disjoint finite site sets
has exact product probability, including complements and varying p. -/
theorem siteLaw_iInter_eq_prod_of_disjoint_support {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) (D : ι → Set Site) (hD : Pairwise (Disjoint on D))
    (hF : ∀ i, (D i).Finite) (E : ι → Set Config) (hE : ∀ i, ReadsColors (D i) (E i)) :
    (siteLaw p).real (⋂ i, E i) = ∏ i, (siteLaw p).real (E i) := by
  let Φ := infiniteSiteDissection (A := Bool) (maskEquiv D hD)
  let μe := Measure.infinitePi (fun _ : maskBlock D (none : Option ι) => bernoulliMeasure true false p)
  let μi := fun i : ι => Measure.infinitePi (fun _ : maskBlock D (some i) => bernoulliMeasure true false p)
  let C (i : ι) : Set (maskBlock D (some i) → Bool) := extendColors (D i) ⁻¹' E i
  have hC (i : ι) : MeasurableSet (C i) := by
    let _ : Finite (maskBlock D (some i)) := (hF i).to_subtype
    exact (Set.to_countable _).measurableSet
  have hΦ : MeasurePreserving Φ (siteLaw p) (μe.prod (Measure.pi μi)) :=
    measurePreserving_infiniteSiteDissection (fun _ : Site => bernoulliMeasure true false p) (maskEquiv D hD)
  have he : (⋂ i, E i) = Φ ⁻¹' (univ ×ˢ Set.pi univ C) := by
    ext ω
    simp only [mem_iInter,Set.mem_preimage,Set.mem_prod,Set.mem_univ,true_and,Set.mem_pi]
    constructor
    · intro h i _
      have hi := h i
      rw [(hE i).eq_preimage] at hi
      exact hi
    · intro h i
      rw [(hE i).eq_preimage]
      exact h i trivial
  have hm (i : ι) : (siteLaw p).real (E i) = (μi i).real (C i) := by
    rw [(hE i).eq_preimage]
    change (siteLaw p).real (readColors (D i) ⁻¹' C i) = _
    rw [← map_measureReal_apply (measurePreserving_readColors (D i) p).measurable
      (hC i),(measurePreserving_readColors (D i) p).map_eq]
    rfl
  rw [he,← map_measureReal_apply hΦ.measurable (MeasurableSet.univ.prod (MeasurableSet.univ_pi hC)),
    hΦ.map_eq,measureReal_def,Measure.prod_prod,measure_univ,one_mul,Measure.pi_pi,ENNReal.toReal_prod]
  simp_rw [hm,measureReal_def]

#print axioms siteLaw_finite_harris
#print axioms siteLaw_bad_of_increasing_condition
#print axioms siteLaw_iInter_eq_prod_of_disjoint_support

end KiwiLean.R404.Triangular
