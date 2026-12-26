import KiwiLean.R033.SignedLaplaceFresh
import KiwiLean.R033.WindowPrefixPositive

/-! Any measurable event null after every deterministic translate
of a fresh direct Brownian transform is null for the limiting signed
path as well. This transfers conditional null sets before taking products. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem WindowTilt.signed_null {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {l : ℕ → ℝ} {M : ℝ}
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} (p : WindowTilt F P 0 l K g M)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic 0, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    (inv : ReverseInvariant μ (reverseProposals F 0) 0 f)
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B)
    (null : ∀ v : C(ℝ,ℝ), F.μ {z | freshSigned F z + v ∈ B} = 0) :
    (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) B = 0 := by
  let Q := (μ : Measure ReverseHistory).map (reverseSplit 1)
  let γ := reverseProposals F 0 1
  let A := reverseAccept 1 (Iic 0) f
  let read := fun z : ReverseHead 1 × ReverseHistory => laplaceDecode (z.1 0 + z.2 0)
  have mr : Measurable read := laplaceDecode_meas.comp (by fun_prop)
  have mc := (reverseSplit_continuous 1).measurable
  have domain : ∀ᵐ z ∂Q, z.2 0 ∈ laplaceDomain := by
    have ms : Measurable (fun z : ReverseHead 1 × ReverseHistory => z.2 0) := by fun_prop
    apply (ae_map_iff mc.aemeasurable (ms laplaceDomain_meas)).mpr
    exact p.laplace_support weak 1
  have no : Q (read ⁻¹' B) = 0 := by
    apply prefix_section_null Q γ (reverseAccept_closed ..).measurableSet (mr mb) (inv 1)
      (p.accept_positive cf fp agree weak one_pos)
    filter_upwards [domain] with z hz
    let V := fun y : C(ℝ,ℝ) => laplaceDecode (y + z.2 0)
    have mv : Measurable V := laplaceDecode_meas.comp (by fun_prop)
    change γ ((fun w : ReverseHead 1 => w 0) ⁻¹' (V ⁻¹' B)) = 0
    rw [(firstUnit_preserving F).measure_preimage (mv mb).nullMeasurableSet,
      PathLaw.rowMeasure,Measure.map_apply (firstUnitWindow F).path_meas (mv mb)]
    refine measure_mono_null ?_ (null (laplaceDecode (z.2 0)))
    intro w hw
    change laplaceDecode ((firstUnitWindow F).path w + z.2 0) ∈ B at hw
    rw [laplaceDecode_add (firstUnit_read F w).1 hz] at hw
    exact hw
  have eq : read ∘ reverseSplit 1 = reverseSignedAt 0 := by
    funext z
    change laplaceDecode (z 0 - z 1 + z 1) = laplaceDecode (z 0)
    rw [sub_add_cancel]
  rw [ProbabilityMeasure.map_apply' _ (reverseSignedAt_meas 0).aemeasurable mb,←eq]
  unfold Q at no
  rw [Measure.map_apply mc (mr mb)] at no
  exact no

#print axioms WindowTilt.signed_null
end KiwiLean.R033
