module
public import Mathlib.Probability.IdentDistribIndep

/-! Choosing an unread band of iid inputs.

The transcript may change the set of selected coordinates. The requirement
is that changing only the selected values cannot change the transcript.
The chosen values then have their original joint law, independently of all
the transcript data, including any stopping and selection decisions.
-/
@[expose] public section
namespace KiwiLean.P5a
open ProbabilityTheory MeasureTheory

variable {Ω α ι κ τ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace τ] {μ : Measure Ω} {X : ι → Ω → α}

/-- A recorded decision is insensitive to the values in the band it selects. -/
def Unread (record : (ι → α) → τ) (band : τ → (κ ↪ ι)) : Prop :=
  ∀ x y, (∀ i, i ∉ Set.range (band (record x)) → x i = y i) → record y = record x

def array (X : ι → Ω → α) (ω : Ω) (i : ι) := X i ω

def selected (X : ι → Ω → α) (record : (ι → α) → τ) (band : τ → (κ ↪ ι))
    (ω : Ω) (k : κ) := X (band (record (array X ω)) k) ω

variable {record : (ι → α) → τ} {band : τ → (κ ↪ ι)}

omit [MeasurableSpace α] [MeasurableSpace τ] in
theorem Unread.fiber (h : Unread record band) (t : τ) {x y : ι → α}
    (he : ∀ i, i ∉ Set.range (band t) → x i = y i) : record x = t ↔ record y = t := by
  constructor
  · intro hx
    exact (h x y (by rw [hx]; exact he)).trans hx
  · intro hy
    exact (h y x (by rw [hy]; exact fun i hi => (he i hi).symm)).trans hy

variable [Nonempty α] [MeasurableSingletonClass τ]

theorem Unread.fixed (h : Unread record band) (hr : Measurable record)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (t : τ) {B : Set (κ → α)} (hb : MeasurableSet B) :
    μ ((record ∘ array X) ⁻¹' {t} ∩ selected X record band ⁻¹' B) =
    μ ((record ∘ array X) ⁻¹' {t}) * μ ((fun ω k => X (band t k) ω) ⁻¹' B) := by
  classical
  let T := Set.range (band t)
  let S := Tᶜ
  let pad (x : S → α) (i : ι) := if h : i ∈ S then x ⟨i,h⟩ else Classical.arbitrary α
  let read (x : T → α) (k : κ) := x ⟨band t k,k,rfl⟩
  have hp : Measurable pad := by
    apply Measurable.of_eval
    intro i
    by_cases hx : i ∈ S
    · simpa [pad,hx] using (measurable_pi_apply (X := fun _ : S => α) (⟨i,hx⟩ : S))
    · simp [pad,hx]
  have hq : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  have hI := (hi.indepFun_set S T (disjoint_compl_left) hm).comp (hr.comp hp) hq
  have hF : ((record ∘ pad) ∘ (fun ω (i : S) => X i ω)) ⁻¹' {t} =
      (record ∘ array X) ⁻¹' {t} := by
    ext ω
    apply h.fiber t
    intro i hi
    simp only [pad, dite_eq_left (show i ∈ S from hi)]
    rfl
  have hB : (record ∘ array X) ⁻¹' {t} ∩ selected X record band ⁻¹' B =
      (record ∘ array X) ⁻¹' {t} ∩ (fun ω k => X (band t k) ω) ⁻¹' B := by
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff,Function.comp_apply]
    refine and_congr_right fun ht => ?_
    have hh : selected X record band ω = fun k => X (band t k) ω := by
      funext k; simp only [selected,ht]
    rw [hh]
  have he := hI.measure_inter_preimage_eq_mul {t} B (measurableSet_singleton _) hb
  rw [hF] at he
  rw [hB]
  exact he

variable [Countable τ]

omit [Nonempty α] in
private theorem by_fiber {P : Ω → τ} (hP : Measurable P)
    (A : Set τ) {B : Set Ω} (hB : MeasurableSet B) :
    μ (P ⁻¹' A ∩ B) = ∑' t : A, μ (P ⁻¹' {t.val} ∩ B) := by
  have he : P ⁻¹' A ∩ B = ⋃ t : A, P ⁻¹' {t.val} ∩ B := by
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_iUnion,Set.mem_singleton_iff]
    exact ⟨fun ⟨ha,hb⟩ => ⟨⟨P ω,ha⟩,rfl,hb⟩,fun ⟨t,ht,hb⟩ => ⟨ht.symm ▸ t.property,hb⟩⟩
  rw [he]
  apply measure_iUnion
  · intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij
      (Subtype.ext ((show P ω = i.val from hi.1).symm.trans hj.1))
  · exact fun _ => ((measurableSet_singleton _).preimage hP).inter hB

omit [Nonempty α] in
theorem measurable_selected (hr : Measurable record) (hm : ∀ i, Measurable (X i))
    (band : τ → (κ ↪ ι)) : Measurable (selected X record band) := by
  have hP : Measurable (record ∘ array X) := hr.comp (Measurable.of_eval hm)
  intro B hB
  have he : selected X record band ⁻¹' B =
      ⋃ t : τ, (record ∘ array X) ⁻¹' {t} ∩ (fun ω k => X (band t k) ω) ⁻¹' B := by
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_iUnion,Set.mem_singleton_iff,
      Function.comp_apply]
    exact ⟨fun hw => ⟨_,rfl,hw⟩,fun ⟨t,ht,hw⟩ => by subst t; exact hw⟩
  rw [he]
  exact MeasurableSet.iUnion fun t => ((measurableSet_singleton _).preimage hP).inter
    (hB.preimage (Measurable.of_eval fun k => hm (band t k)))

variable [Countable κ]

/-- The whole selected tuple has its unconditioned product law given any
set of transcripts, with no division by a possibly zero probability. -/
theorem Unread.factor (h : Unread record band) (hr : Measurable record)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (e : κ ↪ ι) (A : Set τ) {B : Set (κ → α)} (hb : MeasurableSet B) :
    μ ((record ∘ array X) ⁻¹' A ∩ selected X record band ⁻¹' B) =
      μ ((record ∘ array X) ⁻¹' A) * μ ((fun ω k => X (e k) ω) ⁻¹' B) := by
  have hP : Measurable (record ∘ array X) := hr.comp (Measurable.of_eval hm)
  have he := by_fiber (μ := μ) hP A MeasurableSet.univ
  simp only [Set.inter_univ] at he
  rw [by_fiber hP A (hb.preimage (measurable_selected hr hm band)),he,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro t
  have hd : IdentDistrib (fun ω k => X (band t.val k) ω) (fun ω k => X (e k) ω) μ μ :=
    IdentDistrib.pi (X := fun k => X (band t.val k)) (Y := fun k => X (e k))
      (fun _ => hl _ _) (hi.precomp (band t.val).injective) (hi.precomp e.injective)
  rw [h.fixed hr hm hi t.val hb, hd.measure_mem_eq hb]

theorem Unread.fresh (h : Unread record band) (hr : Measurable record)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i j, IdentDistrib (X i) (X j) μ μ) (e : κ ↪ ι) :
    IndepFun (record ∘ array X) (selected X record band) μ ∧
    IdentDistrib (selected X record band) (fun ω k => X (e k) ω) μ μ := by
  have : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  have hdist : IdentDistrib (selected X record band) (fun ω k => X (e k) ω) μ μ := by
    have hs := measurable_selected hr hm band
    have he : Measurable (fun ω k => X (e k) ω) := Measurable.of_eval fun _ => hm _
    refine ⟨hs.aemeasurable,he.aemeasurable,?_⟩
    ext B hb
    rw [Measure.map_apply hs hb,Measure.map_apply he hb]
    simpa only [Set.preimage_univ,Set.univ_inter,measure_univ,one_mul] using
      h.factor hr hm hi hl e Set.univ hb
  refine ⟨indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_,hdist⟩
  intro A B _ hb
  exact (h.factor hr hm hi hl e A hb).trans
    (congrArg (_ * ·) (hdist.measure_mem_eq hb).symm)

end KiwiLean.P5a
