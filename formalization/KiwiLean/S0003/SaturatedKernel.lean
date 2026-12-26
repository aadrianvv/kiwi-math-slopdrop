import KiwiLean.S0003.PositiveKernel

/-! Equality in the positive-kernel inequality passes to almost
every component. For an outer product this means equal averages. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped ENNReal
namespace Newton

variable {E T : Type*} [MeasurableSpace E] [MeasurableSpace T]
  (μ ν : Measure E)

def Saturated (K : E × E → ℝ≥0∞) : Prop :=
  cost μ ν K + cost μ ν K = cost μ μ K + cost ν ν K ∧
  cost μ ν K + cost μ ν K ≠ ∞

lemma saturated_mul {K : E × E → ℝ≥0∞} (m : Measurable K) {c : ℝ≥0∞}
    (cf : c ≠ ∞) (h : Saturated μ ν K) :
    Saturated μ ν (fun p => c*K p) := by
  unfold Saturated cost
  simp only [lintegral_const_mul c m,← mul_add]
  exact ⟨congrArg (c * ·) h.1,ENNReal.mul_ne_top cf h.2⟩

lemma saturated_cancel {K : E × E → ℝ≥0∞} (m : Measurable K) {c : ℝ≥0∞}
    (cp : c ≠ 0) (cf : c ≠ ∞) (h : Saturated μ ν (fun p => c*K p)) :
    Saturated μ ν K := by
  unfold Saturated cost at h ⊢
  simp only [lintegral_const_mul c m,← mul_add] at h
  exact ⟨le_antisymm ((ENNReal.mul_le_mul_iff_right cp cf).mp h.1.le)
    ((ENNReal.mul_le_mul_iff_right cp cf).mp h.1.ge),fun e => h.2 (by rw [e,ENNReal.mul_top cp])⟩

lemma square_equal {a b : ℝ≥0∞} (e : a*b+a*b = a*a+b*b) (h : a*b+a*b ≠ ∞) :
    a = b := by
  rw [e] at h
  have ha : a ≠ ∞ := fun he => h (by simp [he])
  have hb : b ≠ ∞ := fun he => h (by simp [he])
  have J := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ha hb) (ENNReal.mul_ne_top ha hb),
    ENNReal.toReal_add (ENNReal.mul_ne_top ha ha) (ENNReal.mul_ne_top hb hb)] at J
  simp only [ENNReal.toReal_mul] at J
  exact (ENNReal.toReal_eq_toReal_iff' ha hb).mp (by nlinarith)

variable [SFinite μ] [SFinite ν]

lemma saturated_outer {f : E → ℝ≥0∞} (m : Measurable f)
    (h : Saturated μ ν (fun p => f p.1 * f p.2)) :
    (∫⁻ y, f y ∂μ) = ∫⁻ y, f y ∂ν := by
  unfold Saturated cost at h
  simp only [lintegral_prod_mul m.aemeasurable m.aemeasurable] at h
  exact square_equal h.1 h.2

lemma saturated_integral (γ : Measure T) [SFinite γ] {K : T → E × E → ℝ≥0∞}
    (m : Measurable (Function.uncurry K)) (h : ∀ᵐ t ∂γ, Positive μ ν (K t))
    (e : Saturated μ ν (fun p => ∫⁻ t, K t p ∂γ)) :
    ∀ᵐ t ∂γ, Saturated μ ν (K t) := by
  have B (P Q : Measure E) [SFinite P] [SFinite Q] :
      cost P Q (fun p => ∫⁻ t, K t p ∂γ) = ∫⁻ t, cost P Q (K t) ∂γ :=
    (lintegral_lintegral_swap (μ := γ) (ν := P.prod Q) m.aemeasurable).symm
  have M (P Q : Measure E) [SFinite P] [SFinite Q] :
      Measurable (fun t => cost P Q (K t)) := m.lintegral_prod_right
  unfold Saturated at e
  simp only [B,← lintegral_add_left (M μ ν),← lintegral_add_left (M μ μ)] at e
  have eq := ae_eq_of_ae_le_of_lintegral_le (f := fun t => cost μ ν (K t) + cost μ ν (K t))
    (g := fun t => cost μ μ (K t) + cost ν ν (K t)) h e.2
    ((M μ μ).add (M ν ν)).aemeasurable e.1.ge
  have l := ae_lt_top (f := fun t => cost μ ν (K t) + cost μ ν (K t))
    ((M μ ν).add (M μ ν)) e.2
  filter_upwards [eq,l] with t ht hl using ⟨ht,hl.ne⟩

end Newton
end KiwiLean.S0003
