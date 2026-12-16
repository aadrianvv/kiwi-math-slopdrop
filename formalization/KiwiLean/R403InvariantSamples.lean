import KiwiLean.R403Koopman
import KiwiLean.R403BandSpace
import KiwiLean.R403GlobalExchange

/-! # R403: bounded normal-invariant samples

Truncations preserve the normal invariants and converge in L². A
countable dense bounded family and its conjugate family therefore
give dense families of translates in the invariant fibre as well.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Topology TopologicalSpace SchwartzMap
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace Real

noncomputable section
namespace KiwiLean.R403.Transfer.Action

open Trace

variable {E X : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace X] {μ : Measure X}
local notation "adj" => ContinuousLinearMap.adjoint

variable {F : Submodule ℂ (Lp ℂ 2 μ)}

namespace Invariant

variable [NormedSpace ℝ E] {a : Action E μ} {η : E}
  (levels : ∀ g : (Lp ℂ 2 μ), g ∈ F ↔ ∀ h : ℝ, ∀ᵐ x ∂μ, g (a.τ (h • η) x) = g x)

include levels in
theorem compose (f : F) (g : (Lp ℂ 2 μ)) (p : ℂ → ℂ) (hp : ∀ᵐ ω ∂μ, g ω = p ((f : (Lp ℂ 2 μ)) ω)) :
    g ∈ F := by
  apply (levels g).mpr
  intro h
  filter_upwards [hp, (a.preserving (h • η)).quasiMeasurePreserving.ae hp,
    (levels f).mp f.2 h] with ω ho hp' hf
  rw [hp', hf, ho]

include levels in
private theorem approximate (f : F) :
    ∃ b : ℕ → F, (∀ n : ℕ, ∀ᵐ ω ∂μ, ‖(b n : (Lp ℂ 2 μ)) ω‖ ≤ (n : ℝ)) ∧ Tendsto b atTop (𝓝 f) := by
  let s := fun n : ℕ => {ω | ‖(f : (Lp ℂ 2 μ)) ω‖ ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (s n) :=
    measurableSet_le (Lp.stronglyMeasurable (f : (Lp ℂ 2 μ))).measurable.norm measurable_const
  have hm (n : ℕ) := (Lp.memLp (f : (Lp ℂ 2 μ))).indicator (hs n).nullMeasurableSet
  let g := fun n => (hm n).toLp _
  have hg (n : ℕ) : ∀ᵐ ω ∂μ, g n ω = if ‖(f : (Lp ℂ 2 μ)) ω‖ ≤ (n : ℝ) then (f : (Lp ℂ 2 μ)) ω else 0 := by
    filter_upwards [(hm n).coeFn_toLp] with ω he
    exact he
  let b := fun n => (⟨g n, compose levels f _ (fun z => if ‖z‖ ≤ (n : ℝ) then z else 0)
    (hg n)⟩ : F)
  refine ⟨b, fun n => ?_, ?_⟩
  · filter_upwards [hg n] with ω he
    change ‖g n ω‖ ≤ _
    rw [he]
    split
    · assumption
    · simp
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  let d := fun (n : ℕ) ω => ‖(g n - (f : (Lp ℂ 2 μ))) ω‖ ^ 2
  have hd (n : ℕ) : ∀ᵐ ω ∂μ, d n ω =
      if ‖(f : (Lp ℂ 2 μ)) ω‖ ≤ (n : ℝ) then 0 else ‖(f : (Lp ℂ 2 μ)) ω‖ ^ 2 := by
    filter_upwards [hg n, Lp.coeFn_sub (g n) (f : (Lp ℂ 2 μ))] with ω he hu
    simp only [d, hu, Pi.sub_apply, he]
    split <;> simp
  have ht : Tendsto (fun n => ∫ ω, d n ω ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => ‖(f : (Lp ℂ 2 μ)) ω‖ ^ 2)
    · exact fun n => ((Lp.stronglyMeasurable (g n - (f : (Lp ℂ 2 μ)))).measurable.norm.pow_const
        2).aestronglyMeasurable
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (f : (Lp ℂ 2 μ)))).mp (Lp.memLp _)
    · intro n
      filter_upwards [hd n] with ω he
      rw [he]
      split
      · simp
      · exact le_of_eq (Real.norm_of_nonneg (sq_nonneg _))
    · filter_upwards [ae_all_iff.mpr hd] with ω hω
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖(f : (Lp ℂ 2 μ)) ω‖)]
        with n hn
      rw [hω, ite_eq_left hn]
  simp only [d, vector_integral, integral_zero] at ht
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp ht

include levels in
theorem samples [SeparableSpace F] :
    ∃ b : ℕ → F, DenseRange b ∧ ∀ i : ℕ, ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖(b i : (Lp ℂ 2 μ)) ω‖ ≤ C := by
  let D := {f : F | ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖(f : (Lp ℂ 2 μ)) ω‖ ≤ C}
  have hD : Dense D := by
    intro f
    obtain ⟨b,hb,ht⟩ := approximate levels f
    exact mem_closure_iff_seq_limit.mpr ⟨b, fun n => ⟨(n : ℝ), hb n⟩, ht⟩
  have : Nonempty D := hD.nonempty.to_subtype
  exact ⟨fun i => (denseSeq D i).1, hD.denseRange_val.comp
    (denseRange_denseSeq D) continuous_subtype_val, fun i => (denseSeq D i).2⟩

def conjugate (f : F) : F :=
  ⟨star (f : (Lp ℂ 2 μ)), compose levels f _ (starRingEnd ℂ) (Lp.coeFn_star _)⟩

theorem conjugate_ae (f : F) :
    ∀ᵐ ω ∂μ, (conjugate levels f : (Lp ℂ 2 μ)) ω = conj ((f : (Lp ℂ 2 μ)) ω) := Lp.coeFn_star _

omit [NormedSpace ℝ E] in
private theorem norm_eq {f g : (Lp ℂ 2 μ)} (he : ∀ᵐ ω ∂μ, ‖f ω‖ = ‖g ω‖) : ‖f‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae
    (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g) he]

theorem norm_conjugate (f : F) : ‖conjugate levels f‖ = ‖f‖ := by
  apply norm_eq (f := (conjugate levels f : (Lp ℂ 2 μ))) (g := (f : (Lp ℂ 2 μ)))
  filter_upwards [conjugate_ae levels f] with ω he
  rw [he, Complex.norm_conj]

theorem continuous_conjugate : Continuous (conjugate levels) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  apply norm_eq (f := (conjugate levels f : (Lp ℂ 2 μ)) - (conjugate levels g : (Lp ℂ 2 μ)))
    (g := (f : (Lp ℂ 2 μ)) - (g : (Lp ℂ 2 μ)))
  filter_upwards [Lp.coeFn_sub (conjugate levels f : (Lp ℂ 2 μ)) (conjugate levels g : (Lp ℂ 2 μ)),
    Lp.coeFn_sub (f : (Lp ℂ 2 μ)) (g : (Lp ℂ 2 μ)), conjugate_ae levels f, conjugate_ae levels g] with ω hs h h₁ h₂
  rw [hs, Pi.sub_apply, h, Pi.sub_apply, h₁, h₂, ← map_sub, Complex.norm_conj]

theorem conjugate_surj : Function.Surjective (conjugate levels) := by
  intro f
  exact ⟨conjugate levels f, Subtype.ext (star_star (f : (Lp ℂ 2 μ)))⟩

include levels in
private theorem moved_mem (y : E) (f : F) : a.koopman y (f : (Lp ℂ 2 μ)) ∈ F := by
  apply (levels _).mpr
  intro h
  filter_upwards [a.coe_koopman y f,
    (a.preserving (h • η)).quasiMeasurePreserving.ae (a.coe_koopman y f),
    (a.preserving y).quasiMeasurePreserving.ae ((levels _).mp f.2 h)] with ω h₁ h₂ h₃
  rw [h₂, ← a.add, add_comm, a.add, h₃, h₁]

def moved (y : E) (f : F) : F := ⟨a.koopman y f, moved_mem levels y f⟩

theorem moved_surj (y : E) : Function.Surjective (moved levels y) := by
  intro f
  refine ⟨moved levels (-y) f, Subtype.ext ?_⟩
  change a.koopman y (a.koopman (-y) (f : (Lp ℂ 2 μ))) = f
  rw [← a.koopman_add, add_neg_cancel, a.koopman_zero]

theorem continuous_moved (y : E) : Continuous (moved levels y) :=
  ((a.koopman y).continuous.comp continuous_subtype_val).subtype_mk _

theorem moved_zero (f : F) : moved levels 0 f = f :=
  Subtype.ext (a.koopman_zero (f : (Lp ℂ 2 μ)))

theorem norm_moved (y : E) (f : F) : ‖moved levels y f‖ = ‖f‖ :=
  a.norm_koopman y (f : (Lp ℂ 2 μ))

theorem continuous_move (hT : ∀ f, Continuous (fun y ↦ a.koopman y f)) (f : F) :
    Continuous (fun y ↦ moved levels y f) := (hT f).subtype_mk _

end Invariant
end KiwiLean.R403.Transfer.Action
