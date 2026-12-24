import KiwiLean.S0005.CutEstimate

/-! # Testing Brownian estimates until the first observed visit to a disk -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set Filter
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ} {s t T r : ℝ} {A : Set Ω}

def away (W : ℝ → Ω → ℂ) (r : ℝ) (S : Set ℝ) : Set Ω :=
  {ω | ∀ t ∈ S, r ≤ ‖W t ω‖^2}

theorem Past.later (p : Past W s A) (hst : s ≤ t) : Past W t A := by
  obtain ⟨B,mB,rfl⟩ := p
  let f (z : ℝ → ℂ) := fun u => z (min s u)
  have m : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨_,m mB,?_⟩
  rw [← preimage_comp]
  have e : f ∘ history W t = history W s := by
    funext ω u
    simp [f,history,← min_assoc,min_eq_right hst]
  rw [e]

theorem Past.check (p : Past W s A) (hs : 0 ≤ s) (r : ℝ) :
    Past W s (A ∩ {ω | r ≤ ‖W s ω‖^2}) := by
  obtain ⟨B,mB,rfl⟩ := p
  refine ⟨B ∩ {z | r ≤ ‖z s‖^2}, mB.inter (measurableSet_le measurable_const
    (by fun_prop)),?_⟩
  ext ω
  simp [history,max_eq_right hs]

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem away_meas (h : Brownian μ W) (r : ℝ) {S : Set ℝ} (hc : S.Countable) :
    MeasurableSet (away W r S) := by
  simp only [away, ofPred_forall]
  exact MeasurableSet.biInter hc fun t _ => measurableSet_le measurable_const
    ((h.at_meas t).norm.pow_const _)

theorem clip [IsProbabilityMeasure μ] (h : Brownian μ W) {f : Ω → ℝ}
    (hi : Integrable f μ) (p : Past W s A) (neg : ∀ ω, ‖W s ω‖^2 < r → f ω ≤ 0) :
    ∫ ω in A, f ω ∂μ ≤ ∫ ω in A ∩ {ω | r ≤ ‖W s ω‖^2}, f ω ∂μ := by
  have m : MeasurableSet {ω | r ≤ ‖W s ω‖^2} :=
    measurableSet_le measurable_const ((h.at_meas s).norm.pow_const _)
  rw [← integral_inter_add_sdiff m (hi.integrableOn (s:=A))]
  apply add_le_of_nonpos_right
  exact integral_nonpos_of_ae (by
    filter_upwards [ae_restrict_mem ((p.meas h).diff m)] with ω hw
    exact neg ω (not_le.mp hw.2))

variable [IsProbabilityMeasure μ]

theorem finite_test (h : Brownian μ W) {F : ℝ → Ω → ℝ} {M : ℝ}
    (hi : ∀ u ∈ Icc 0 T, Integrable (F u) μ)
    (step : ∀ u v, 0 ≤ u → u < v → v ≤ T → ∀ B, Past W u B →
      ∫ ω in B, F u ω ∂μ ≤ ∫ ω in B, F v ω ∂μ)
    (neg : ∀ u ∈ Icc 0 T, ∀ ω, ‖W u ω‖^2 < r → F u ω ≤ 0)
    (cap : ∀ u ∈ Icc 0 T, ∀ ω, F u ω ≤ M)
    (p : Past W s A) (hs : s ∈ Icc 0 T)
    (S : Finset ℝ) (sub : (S : Set ℝ) ⊆ Icc s T) :
    ∫ ω in A, F s ω ∂μ ≤ μ.real (A ∩ away W r S) * M := by
  induction S using Finset.induction_on_min generalizing s A with
  | empty =>
    have e : away W r (∅ : Finset ℝ) = univ := by ext; simp [away]
    rw [e,inter_univ,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (hi s hs).integrableOn (integrable_const _).integrableOn
      (p.meas h) fun ω _ => cap s hs ω
  | insert t S lt ih =>
    have ht : t ∈ Icc s T := sub (Finset.mem_insert_self ..)
    have ht' : t ∈ Icc 0 T := ⟨hs.1.trans ht.1,ht.2⟩
    have adv : ∫ ω in A, F s ω ∂μ ≤ ∫ ω in A, F t ω ∂μ := by
      rcases ht.1.eq_or_lt with rfl | l
      · exact le_rfl
      exact step s t hs.1 l ht.2 A p
    have pt := p.later ht.1
    have sub' : (S : Set ℝ) ⊆ Icc t T :=
      fun x hx => ⟨(lt x hx).le,(sub (Finset.mem_insert_of_mem hx)).2⟩
    have eq : A ∩ away W r (insert t S : Finset ℝ) =
        (A ∩ {ω | r ≤ ‖W t ω‖^2}) ∩ away W r S := by
      ext ω
      simp [away,and_assoc]
    rw [eq]
    exact adv.trans ((clip h (hi t ht') pt (neg t ht')).trans
      (ih (pt.check ht'.1 r) ht' sub'))

theorem countable_test (h : Brownian μ W) (p : Past W s A)
    {S : Set ℝ} (hc : S.Countable) {x M : ℝ}
    (bd : ∀ D : Finset ℝ, (D : Set ℝ) ⊆ S → x ≤ μ.real (A ∩ away W r D) * M) :
    x ≤ μ.real (A ∩ away W r S) * M := by
  classical
  let : Countable S := hc
  let ts (D : Finset S) := D.image Subtype.val
  let E (D : Finset S) := A ∩ away W r (ts D)
  have ant : Antitone E := by
    intro I J sub ω hw
    exact ⟨hw.1,fun t ht => hw.2 t (Finset.image_mono Subtype.val sub ht)⟩
  have eq : (⋂ D, E D) = A ∩ away W r S := by
    ext ω
    rw [mem_iInter]
    constructor
    · exact fun b => ⟨(b ∅).1,fun u hu => (b {⟨u,hu⟩}).2 u (by simp [ts])⟩
    intro hw D
    refine ⟨hw.1,fun u hu => hw.2 u ?_⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hu
    exact z.property
  have m (D : Finset S) : MeasurableSet (E D) :=
    (p.meas h).inter (away_meas h r (ts D).countable_toSet)
  have a := tendsto_measure_iInter_atTop (fun D => (m D).nullMeasurableSet)
    ant ⟨∅,measure_ne_top μ _⟩
  rw [eq] at a
  apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp a |>.mul_const M)
  exact Eventually.of_forall fun D => bd (ts D) (by
    intro u hu
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hu
    exact z.property)

#print axioms finite_test
#print axioms countable_test
end KiwiLean.S0005.Cut
