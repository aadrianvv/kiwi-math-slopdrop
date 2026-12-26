import KiwiLean.R033.ZeroInitialPrice
import KiwiLean.R033.SignedRadialPrice

/-! Conditional price of simultaneously shaving the symmetric barrier at
a fixed physical cut and bounding both heights there. The constants are
uniform over the horizon and the choice of cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def forwardBarrier (h : ℕ) (L η t : ℝ) :=
  L * exp (-η * min (t-log 2) (log ((h:ℝ)+2)-t))

theorem forward_likely_shave (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {L ε : ℝ} (lp : 0 ≤ L) (η : ℝ) (ep : 0 < ε) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ {h : ℕ}, 2 ≤ h → ∀ k : ℕ,
    ∃ U : Set (DyadicWorld F), MeasurableSet U ∧
      (ProbabilityTheory.cond W (symmetricPhysicalEvent F h L η)).real Uᶜ ≤ ε ∧
      ∀ z ∈ U, (∀ sg, initialHeight F h k sg z ≤ D) ∧
        ∀ sg, ∀ t ∈ escapeWindow h,
          wallRead F h sg z t ≤ radialShave (cutClock k) (1/4) δ (forwardBarrier h L η) t := by
  obtain ⟨C,cn,pay⟩ := physical_cut_posterior F
  obtain ⟨B,bn,shave⟩ := signed_radial_price
  let D := 1+4*C/ε
  let δ := min 1 (ε/2/(B+1))
  have dp : 0 < D := by unfold D; positivity
  have pos : 0 < δ := by unfold δ; positivity
  have lim : C/D ≤ ε/4 := by
    apply (div_le_iff₀ dp).mpr
    unfold D
    field_simp
    linarith
  have cost : B*δ ≤ ε/2 := by
    refine le_trans (b := (B+1)*δ) (mul_le_mul_of_nonneg_right (by linarith) pos.le) ?_
    exact (le_div_iff₀' (by positivity : 0 < B+1)).mp (min_le_right ..)
  refine ⟨D,δ,dp,pos,?_⟩
  intro h wh k
  let f := forwardBarrier h L η
  let g := radialShave (cutClock k) (1/4) δ f
  have cf : Continuous f := by unfold f forwardBarrier; fun_prop
  have cg : Continuous g := radialShave_cont _ _ _ cf
  have fp (t) (_ : t ∈ escapeWindow h) : 0 ≤ f t := mul_nonneg lp (exp_pos _).le
  let A := physicalSignedEvent F h (escapeWindow h) f f
  let G := physicalSignedEvent F h (escapeWindow h) g g
  have ma : MeasurableSet A := physical_signed_meas F h _ (escapeWindow_nonempty h) cf cf
  have mg : MeasurableSet G := physical_signed_meas F h _ (escapeWindow_nonempty h) cg cg
  let R := ProbabilityTheory.cond W A
  let E := fun sg => {z | D ≤ initialHeight F h k sg z}
  have each (sg : Bool) : R.real (E sg) ≤ ε/4 := by
    obtain ⟨int,moment⟩ := pay W ind noise h wh _ (escapeWindow_nonempty h) (escapeWindow_band h)
      f f cf cf fp fp sg k
    have nonneg (z : DyadicWorld F) : 0 ≤ initialHeight F h k sg z := by
      unfold initialHeight physicalCutHeight
      exact cutHeight_nonneg _ _ _ _ (fun i _ =>
        mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg ..))
    have m := mul_meas_ge_le_integral_of_nonneg (μ:=W.restrict A) (f:=initialHeight F h k sg)
      (ae_of_all _ nonneg) int.integrableOn D
    rw [measureReal_restrict_apply' ma,inter_comm] at m
    refine le_trans ?_ lim
    apply (le_div_iff₀ dp).mpr
    refine le_trans ?_ ((div_le_div_of_nonneg_right m measureReal_nonneg).trans moment)
    unfold R E
    rw [measureReal_def,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv]
    simp only [measureReal_def]
    exact le_of_eq (by ring)
  have loss : R.real Gᶜ ≤ ε/2 := by
    have sg : G ⊆ A := by
      intro z hz
      have le (t) : g t ≤ f t := sub_le_self _ (mul_nonneg pos.le (exp_pos _).le)
      exact ⟨fun t ht => (hz.1 t ht).trans (le t),fun t ht => (hz.2 t ht).trans (le t)⟩
    have pay : (1-B*δ)*W.real A ≤ W.real G := shave F W ind noise wh _ (escapeWindow_nonempty h)
      (escapeWindow_band h) _ cf fp _ δ ⟨pos.le,min_le_left ..⟩
    have eq : R.real Gᶜ = W.real (A \ G) / W.real A := by
      rw [measureReal_def,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv]
      simp only [measureReal_def,sdiff_eq,div_eq_mul_inv,mul_comm]
    rw [eq]
    by_cases zero : W.real A = 0
    · rw [zero,div_zero]; positivity
    apply le_trans _ cost
    apply (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm zero))).mpr
    rw [measureReal_sdiff sg mg]
    linarith only [pay]
  let T := Gᶜ ∪ (E false ∪ E true)
  have small : R.real T ≤ ε := (measureReal_union_le ..).trans ((add_le_add loss
    ((measureReal_union_le ..).trans (add_le_add (each false) (each true)))).trans_eq (by ring))
  refine ⟨(toMeasurable R T)ᶜ,(measurableSet_toMeasurable ..).compl,?_,?_⟩
  · change R.real _ ≤ _
    rw [compl_compl,measureReal_def,measure_toMeasurable]
    exact small
  intro z hz
  have nt : z ∉ T := fun h => hz (subset_toMeasurable R T h)
  refine ⟨fun sg => le_of_not_ge ?_,(physicalSignedEvent_read F h _ _ z).mp
    (by_contra fun ng => nt (Or.inl ng) : z ∈ G)⟩
  intro high
  apply nt
  right
  cases sg
  · exact Or.inl high
  exact Or.inr high

#print axioms forward_likely_shave
end KiwiLean.R033
