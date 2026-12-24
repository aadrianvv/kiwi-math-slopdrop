import KiwiLean.P5a.MarkedReduction
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! A bounded-density good sublaw yields a bounded-density renewal reward.
There is no independence between an increment and its own mark. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal
noncomputable section

variable {A : Type*} [MeasurableSpace A] [Nonempty A] {μ : Measure (ℕ → A)}
  [IsProbabilityMeasure μ] {G : Set A} {g : A → ℝ} {C : ℝ≥0∞}

/-- A fresh good increment can be translated by any prefix-measurable
offset, even after restricting to an event defined by that prefix. -/
theorem PathLaw.translate_bound (h : PathLaw μ) (hg : MeasurableSet G) (hm : Measurable g)
    (hb : ∀ U : Set ℝ, MeasurableSet U → μ {ω | ω 0 ∈ G ∧ g (ω 0) ∈ U} ≤ C * volume U)
    (i : ℕ) {E : Set (ℕ → A)} (he : MeasurableSet E)
    {z : (ℕ → A) → ℝ} (hz : Measurable z)
    (hp : ∀ x y : ℕ → A, (∀ j < i, x j = y j) → (x ∈ E ↔ y ∈ E) ∧ z x = z y)
    {U : Set ℝ} (hu : MeasurableSet U) :
    μ {ω | ω ∈ E ∧ ω i ∈ G ∧ z ω + g (ω i) ∈ U} ≤ C * volume U * μ E := by
  classical
  let F (ω : ℕ → A) : ℝ × ℝ := (E.indicator (fun _ ↦ (1:ℝ)) ω,z ω)
  let D : Set (ℝ × ℝ) := {u | u.1 = 1}
  have hd : MeasurableSet D := (measurableSet_singleton (1:ℝ)).preimage measurable_fst
  have hf : Measurable F := (measurable_const.indicator he).prodMk hz
  have hf' : F ⁻¹' D = E := by
    ext x
    by_cases hx : x ∈ E <;> simp [D,F,hx]
  let X (ω : ℕ → A) := ω i
  have hx : Measurable X := measurable_pi_apply i
  have hi : IndepFun F X μ := by
    refine Forest.indep_of_disjoint (Classical.arbitrary A) h.indep
      (fun j ↦ measurable_pi_apply j) (Set.Iio_disjoint_Ici (le_refl i)) hf hx ?_ ?_
    · intro x y heq
      obtain ⟨he',hz'⟩ := hp x y (fun _ hj ↦ heq hj)
      by_cases hw : x ∈ E
      · simp [F,hw,he'.mp hw,hz']
      · simp [F,hw,mt he'.mpr hw,hz']
    · intro x y heq
      exact heq (Set.mem_Ici.mpr le_rfl)
  let W : Set ((ℝ × ℝ) × A) := {u | u.1 ∈ D ∧ u.2 ∈ G ∧ u.1.2 + g u.2 ∈ U}
  have hw : MeasurableSet W := (hd.preimage measurable_fst).inter
    ((hg.preimage measurable_snd).inter
      (hu.preimage ((measurable_snd.comp measurable_fst).add (hm.comp measurable_snd))))
  have heq : {ω | ω ∈ E ∧ ω i ∈ G ∧ z ω + g (ω i) ∈ U} =
      (fun ω ↦ (F ω,X ω)) ⁻¹' W := by
    ext ω
    change (ω ∈ E ∧ ω i ∈ G ∧ z ω + g (ω i) ∈ U) ↔
      (ω ∈ F ⁻¹' D ∧ ω i ∈ G ∧ z ω + g (ω i) ∈ U)
    rw [hf']
  rw [heq,← Measure.map_apply (hf.prodMk hx) hw,
    hi.map_prod_eq_prod_map_map hf.aemeasurable hx.aemeasurable,Measure.prod_apply hw]
  have hlin : (∫⁻ u, D.indicator (fun _ ↦ C * volume U) u ∂μ.map F) =
      C * volume U * μ E := by
    rw [lintegral_indicator_const hd,Measure.map_apply hf hd,hf']
  rw [← hlin]
  apply lintegral_mono
  intro u
  change μ.map X (Prod.mk u ⁻¹' W) ≤ D.indicator (fun _ ↦ C * volume U) u
  by_cases hu' : u ∈ D
  · rw [Set.indicator_of_mem hu',Measure.map_apply hx (hw.preimage measurable_prodMk_left)]
    let V := (fun x : ℝ ↦ u.2 + x) ⁻¹' U
    have hv : MeasurableSet V := hu.preimage (measurable_const.add measurable_id)
    have ht : X ⁻¹' (Prod.mk u ⁻¹' W) =
        (fun ω : ℕ → A ↦ ω i) ⁻¹' (G ∩ g ⁻¹' V) := by
      ext ω
      simp only [Set.mem_preimage,W,Set.mem_ofPred_eq,hu',true_and,X,Set.mem_inter_iff,V]
    rw [ht,(h.law i 0).measure_mem_eq (hg.inter (hv.preimage hm))]
    exact (hb V hv).trans_eq (congrArg (C * ·) (measure_preimage_add volume u.2 U))
  · have hem : Prod.mk u ⁻¹' W = ∅ := by ext a; simp [W,hu']
    rw [hem,measure_empty]
    exact bot_le

theorem PathLaw.pay_density (h : PathLaw μ) (hg : MeasurableSet G)
    (hq : missProb μ G < 1) (hm : Measurable g)
    (hb : ∀ U : Set ℝ, MeasurableSet U → μ {ω | ω 0 ∈ G ∧ g (ω 0) ∈ U} ≤ C * volume U)
    {U : Set ℝ} (hu : MeasurableSet U) :
    μ (pay g G ⁻¹' U) ≤ C * volume U * ENNReal.ofReal ((1-missProb μ G)⁻¹) := by
  let z (i : ℕ) (ω : ℕ → A) := walk (sample (increments g) ω) i
  let E (i : ℕ) := {ω | ω ∈ misses G i ∧ ω i ∈ G ∧ z i ω + g (ω i) ∈ U}
  have hE (i : ℕ) : μ (E i) ≤ C * volume U * μ (misses G i) := by
    refine h.translate_bound hg hm hb i (measurable_misses hg i)
      ((measurable_walk i).comp (h.increments_iid hm).sample_meas) ?_ hu
    intro x y he
    rw [mem_misses,mem_misses]
    exact ⟨forall_congr' (fun j ↦ forall_congr' (fun hj ↦ by rw [he j hj])),
      sum_congr rfl (fun j hj ↦ congrArg g (he j (mem_range.mp hj)))⟩
  have hs : pay g G ⁻¹' U ≤ᵐ[μ] ⋃ i, E i := by
    filter_upwards [h.first_pos hg hq] with ω hw
    intro hω
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    obtain ⟨h₁,h₂⟩ := first_iff.mp hi
    refine Set.mem_iUnion.mpr ⟨i,h₁,h₂,?_⟩
    change pay g G ω ∈ U at hω
    rw [pay,hi,walk,sum_range_succ] at hω
    exact hω
  refine (measure_mono_ae hs).trans ((measure_iUnion_le E).trans
    ((ENNReal.tsum_le_tsum hE).trans_eq ?_))
  rw [ENNReal.tsum_mul_left]
  have hq₀ : 0 ≤ missProb μ G := measureReal_nonneg
  have hh : (∑' i, μ (misses G i)) = ENNReal.ofReal ((1-missProb μ G)⁻¹) := by
    rw [← tsum_geometric_of_lt_one hq₀ hq,ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ (pow_nonneg hq₀ i)) (summable_geometric_of_lt_one hq₀ hq)]
    refine tsum_congr fun i ↦ ?_
    rw [← h.misses_mass hg i,ofReal_measureReal]
  rw [hh]

#print axioms PathLaw.pay_density
end
end KiwiLean.P5a.Renewal
