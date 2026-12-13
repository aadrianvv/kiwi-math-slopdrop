import KiwiLean.P4a.LampertiRegular
import KiwiLean.P4a.MarkovWindow
import KiwiLean.P4a.ShiftKilling

/-! Positive Hilbert–Schmidt density for an arbitrary countable killing grid,
in terms of a finite-energy shift orthogonal to the two endpoint states. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real
open scoped RealInnerProductSpace
noncomputable section

variable {Ω ι κ S : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H t : ℝ} [MeasurableSpace S]
    {μ : Measure S} {Z : ℝ → Ω → S} {r : S → ℝ}

theorem output_standard (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (s : ℝ) :
    HasLaw ⇑(J (lampertiLoad h₀ h₁ s)) (gaussianReal 0 1) P := by
  have hn : ‖lampertiLoad h₀ h₁ s‖₊^2 = 1 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_pow,coe_nnnorm,NNReal.coe_one,← real_inner_self_eq_norm_sq,corr_gram,
      sub_self,abs_zero,corr_zero h₀]
  simpa only [hn] using hJ (lampertiLoad h₀ h₁ s)

theorem output_boundary (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (s : ℝ) :
    ∀ᵐ ω ∂P, J (lampertiLoad h₀ h₁ s) ω ≠ 0 := by
  have h := output_standard hJ h₀ h₁ s
  apply ae_of_ae_map h.aemeasurable (p := fun y ↦ y ≠ 0)
  rw [h.map_eq]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [ae_iff]
  simp

theorem readout_standard (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) {s : ℝ} (hz : HasLaw (Z s) μ P) (hr : Measurable r)
    (he : ∀ v, ⇑(J (lampertiLoad h₀ h₁ v)) =ᵐ[P] r ∘ Z v) :
    HasLaw r (gaussianReal 0 1) μ := by
  refine ⟨hr.aemeasurable,?_⟩
  rw [← hz.map_eq,AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hz.aemeasurable,
    ← Measure.map_congr (he s)]
  exact (output_standard hJ h₀ h₁ s).map_eq

theorem negative_nonzero (hr : HasLaw r (gaussianReal 0 1) μ) :
    μ.restrict (negative r) ≠ 0 := by
  intro he
  have hm : μ (negative r) = 0 := by rw [← Measure.restrict_apply_univ,he]; rfl
  have hs : gaussianReal 0 1 (Iio 0) = 0 := by
    rw [← hr.map_eq,Measure.map_apply_of_aemeasurable hr.aemeasurable measurableSet_Iio]
    exact hm
  have hv : (volume : Measure ℝ) (Iio 0) = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero hs
  exact (isOpen_Iio.measure_pos volume (nonempty_Iio : (Iio (0:ℝ)).Nonempty)).ne' hv

theorem window_density [Countable ι] [Countable κ] [IsFiniteMeasure μ] [IsFiniteMeasure P]
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hz : ∀ s, Measurable (Z s)) (hr : Measurable r)
    (he : ∀ v, ⇑(J (lampertiLoad h₀ h₁ v)) =ᵐ[P] r ∘ Z v)
    (s : ℝ) (q : ι → ℝ) (hq : ∀ i, q i ∈ Icc 0 t) {i j : ι} (hi : q i = 0) (hj : q j = t)
    (hf : EquivalentL2 (μ.prod μ) (P.map fun ω ↦ (Z s ω,Z (s+t) ω)))
    (u : κ → Paired) (R : (κ → ℝ) → S × S) (hR : Measurable R)
    (hu : ∀ ω, R (fun j ↦ J (u j) ω) = (Z s ω,Z (s+t) ω))
    {b : Paired} (hb : ∀ j, ⟪u j,b⟫ = 0)
    {g : ℝ → ℝ} (hg : Dip t g)
    (hv : ∀ x ∈ Icc 0 t, ⟪lampertiLoad h₀ h₁ (s+x),b⟫ = g x) :
    EquivalentL2 ((μ.restrict (negative r)).prod (μ.restrict (negative r)))
      ((P.restrict (window Z r q s)).map fun ω ↦ (Z s ω,Z (s+t) ω)) := by
  rw [Measure.restrict_congr_set (window_eq he q s)]
  let X := fun ω k ↦ J (lampertiLoad h₀ h₁ (s+q k)) ω
  have hX : Measurable X := Measurable.of_eval fun _ ↦ Isonormal.eval_meas _ _
  refine killed_shift hX ((hz s).prodMk (hz _)) hf (lamperti_regular hJ h₀ h₁ s q)
    hg hq hi hj hr ?_ ?_ (output_boundary hJ h₀ h₁ _) (output_boundary hJ h₀ h₁ _) ?_
  · simpa only [X,hi,add_zero,Filter.EventuallyEq,Function.comp_apply] using he s
  · simpa only [X,hj,Filter.EventuallyEq,Function.comp_apply] using he (s+t)
  intro m
  have hh := Isonormal.keep_ac hJ u (fun k ↦ lampertiLoad h₀ h₁ (s+q k)) hR hb
    (g := fun k ↦ g (q k)) (fun k ↦ hv _ (hq k)) m
  simp only [hu] at hh
  exact hh

#print axioms readout_standard
#print axioms negative_nonzero
#print axioms window_density
end
end KiwiLean.P4a
