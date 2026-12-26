import KiwiLean.R007.GeometricArrays

/-! # Harris correlation on the independent geometric wings -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal Classical Topology

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]

def PositivePair (P : Measure α) (R : α → α → Prop) : Prop :=
  ∀ f g : α → ℝ≥0∞, (∀ x y, R x y → f x ≤ f y) → (∀ x y, R x y → g x ≤ g y) →
    (∫⁻ x, f x ∂P) * (∫⁻ x, g x ∂P) ≤ ∫⁻ x, f x * g x ∂P

private theorem ordered_cross {a b c d : ℝ≥0∞} (h : a ≤ b) (h' : c ≤ d) :
    a*d + b*c ≤ a*c + b*d := by
  obtain ⟨x,rfl⟩ := exists_add_of_le h
  obtain ⟨y,rfl⟩ := exists_add_of_le h'
  apply le_trans (le_add_of_nonneg_right (show 0 ≤ x*y by exact bot_le))
  exact le_of_eq (by ring)

theorem positive_total (P : Measure α) [IsProbabilityMeasure P]
    {R : α → α → Prop} (ht : ∀ x y, R x y ∨ R y x) : PositivePair P R := by
  intro f g hf hg
  have aux (x y : α) : f x * g y + f y * g x ≤ f x * g x + f y * g y := by
    rcases ht x y with h|h
    · exact ordered_cross (hf x y h) (hg x y h)
    simpa only [add_comm] using ordered_cross (hf y x h) (hg y x h)
  have h := lintegral_mono (μ:=P) (fun x => lintegral_mono (μ:=P) (aux x))
  simp only [lintegral_add_left (measurable_of_countable _),lintegral_const,
    measure_univ,mul_one,lintegral_mul_const _ (measurable_of_countable _),
    lintegral_const_mul _ (measurable_of_countable _),←two_mul] at h
  have he := mul_le_mul_right h ((2:ℝ≥0∞)⁻¹)
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num),one_mul] using he

theorem PositivePair.prod {P : Measure α} {Q : Measure β}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : α → α → Prop} {S : β → β → Prop} (hp : PositivePair P R)
    (hq : PositivePair Q S) (hr : ∀ x, R x x) (hs : ∀ y, S y y) :
    PositivePair (P.prod Q) (fun x y => R x.1 y.1 ∧ S x.2 y.2) := by
  intro f g hf hg
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable,
    lintegral_prod _ (measurable_of_countable _).aemeasurable,lintegral_prod _ (measurable_of_countable _).aemeasurable]
  apply (hp _ _ (fun x y h => lintegral_mono fun z => hf (x,z) (y,z) ⟨h,hs z⟩)
    (fun x y h => lintegral_mono fun z => hg (x,z) (y,z) ⟨h,hs z⟩)).trans
  exact lintegral_mono fun x => hq _ _
    (fun y z h => hf (x,y) (x,z) ⟨hr x,h⟩) (fun y z h => hg (x,y) (x,z) ⟨hr x,h⟩)

theorem PositivePair.pi {n : ℕ} (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {R : α → α → Prop} (hr : ∀ x y, R x y ∨ R y x) :
    PositivePair (Measure.pi μ) (fun x y => ∀ i, R (x i) (y i)) := by
  induction n with
  | zero => exact positive_total _ fun x y => Or.inl (fun i => Fin.elim0 i)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0
    have H := (measurePreserving_piFinSuccAbove μ 0).symm
    have hh := (positive_total (μ 0) hr).prod (ih (fun i => μ (Fin.succAbove 0 i)))
      (fun x => (hr x x).elim id id) (fun x i => (hr _ _).elim id id)
    have hmono (x y : α × (Fin n → α)) (h : R x.1 y.1 ∧ ∀ i, R (x.2 i) (y.2 i)) :
        ∀ i, R (e.symm x i) (e.symm y i) := by
      rw [Fin.forall_iff_succAbove 0]
      simpa [e] using h
    intro f g hf hg
    rw [← H.lintegral_comp (measurable_of_countable f),← H.lintegral_comp (measurable_of_countable g),
      ← H.lintegral_comp (measurable_of_countable _)]
    exact hh _ _ (fun x y h => hf _ _ (hmono x y h)) (fun x y h => hg _ _ (hmono x y h))

#print axioms PositivePair.pi
end KiwiLean.R007.Switch.Low
