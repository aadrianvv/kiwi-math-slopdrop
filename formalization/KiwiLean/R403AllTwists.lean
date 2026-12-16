import KiwiLean.R403TwistContinuity

/-!
# R403 Part II: extending commutation from countably many twists

No boundedness assertion is made for the whole sample family. Test the
commutation on two bounded elementary tensors and first move the adjoint
twist to the second tensor, where L² convergence of the coefficients suffices.
-/

open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace Set Topology
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KiwiLean.R403.Transfer.Action
open Trace
open scoped TwistsBy
local notation "adj" => ContinuousLinearMap.adjoint

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {a : Action E μ} {t : L →L[ℝ] E}
    {F : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace F] {v : F}
local notation "H" => Lp ℂ 2 μ

set_option maxHeartbeats 1800000 in
omit [InnerProductSpace ℝ E] in
theorem bounded_ext [SeparableSpace H] (a : Action E μ) {f g : Sections L H}
    (h : ∀ (φ : 𝓢(L,ℂ)) (u : H) (C : ℝ), (∀ᵐ ω ∂μ, ‖u ω‖ ≤ C) →
      ⟪f,packet φ u⟫ = ⟪g,packet φ u⟫) : f = g := by
  let S : Submodule ℂ H := ⊤
  have inv (f : H) : f ∈ S ↔ ∀ i : Fin 0, ∀ᵐ ω ∂μ, f (a.τ ((fun _ : Fin 0 => (0:E)) i) ω) = f ω :=
    ⟨fun _ i => Fin.elim0 i,fun _ => Submodule.mem_top⟩
  obtain ⟨b,bd,bB⟩ := Invariant.samples inv
  have hd : DenseRange (fun i ↦ (b i : H)) :=
    (show Function.Surjective (fun z : S => (z : H)) from fun x => ⟨⟨x,Submodule.mem_top⟩,rfl⟩).denseRange.comp
      bd continuous_subtype_val
  have hi (z : Sections L H) (u : H) : LocallyIntegrable (fun x ↦ ⟪z x,u⟫) := by
    have hu : MemLp (fun x ↦ ⟪z x,u⟫) 2 := by
      refine (Lp.memLp z).of_le_mul (c := ‖u‖)
        ((Lp.aestronglyMeasurable z).inner aestronglyMeasurable_const) ?_
      exact Eventually.of_forall fun x ↦ by
        simpa only [mul_comm] using norm_inner_le_norm (𝕜 := ℂ) (z x) u
    exact hu.locallyIntegrable (by norm_num)
  have he (z : Sections L H) (u : H) (φ : 𝓢(L,ℂ)) :
      (∫ x, φ x • ⟪z x,u⟫) = ⟪z,packet φ u⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [packet_ae φ u] with x hx
    rw [hx, inner_smul_right, smul_eq_mul]
  have hae (i : ℕ) : ∀ᵐ x, ⟪f x,(b i : H)⟫ = ⟪g x,(b i : H)⟫ := by
    obtain ⟨C,hC⟩ := bB i
    apply schwartz_ext (hi f _) (hi g _)
    intro φ _
    rw [he, he, h φ _ C hC]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hae] with x hx
  apply ext_inner_right ℂ
  intro u
  apply hd.induction_on (p := fun z ↦ ⟪f x,z⟫ = ⟪g x,z⟫) u
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  exact hx

namespace PacketData
variable (D : PacketData a F v t)
include D

theorem twistsBy (i : ℕ) : TwistsBy a t (D.b i 0 : H) (D.Z i) := by
  intro f
  filter_upwards [D.lift i f] with x hx
  rw [hx, ← D.translation]
  exact D.mul i x (f x)

set_option maxHeartbeats 2100000 in
theorem commutes_all [SeparableSpace H] {T Z : EndSec L H}
    (hT : ∀ i, Commute T (D.Z i)) {b : F}
    (hz : TwistsBy a t (b : H) Z) : Commute T Z := by
  obtain ⟨B,hB,hlim⟩ := mem_closure_iff_seq_limit.mp (D.dense_b b)
  change ∀ j, ∃ i, D.b i 0 = B j at hB
  choose n hn using hB
  have ht : Tendsto (fun j ↦ (D.b (n j) 0 : H)) atTop (𝓝 (b : H)) := by
    have he (j) : D.b (n j) 0 = B j := hn j
    simp_rw [he]
    exact (continuous_subtype_val.tendsto b).comp hlim
  have hval (p q : Sections L H) (hp : Tendsto (fun j ↦ D.Z (n j) p) atTop (𝓝 (Z p)))
      (hq : Tendsto (fun j ↦ adj (D.Z (n j)) q) atTop (𝓝 (adj Z q))) :
      ⟪T (Z p),q⟫ = ⟪Z (T p),q⟫ := by
    have h₁ := ((T.continuous.tendsto _).comp hp).inner (𝕜 := ℂ) (tendsto_const_nhds (x := q))
    have h₂ := (tendsto_const_nhds (x := T p)).inner (𝕜 := ℂ) hq
    rw [← ContinuousLinearMap.adjoint_inner_right Z]
    refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
    exact Eventually.of_forall fun j ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ← mul_apply_eq_comp, (hT (n j)).eq]
  have hcheck (φ : 𝓢(L,ℂ)) (u : H) (C : ℝ) (hu : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C) :
      T (Z (packet φ u)) = Z (T (packet φ u)) := by
    apply bounded_ext a
    intro ψ w e hw
    exact hval _ _ (TwistsBy.converge (fun j ↦ D.twistsBy (n j)) hz ht φ hu)
      (TwistsBy.converge (fun j ↦ (D.twistsBy (n j)).adjoint) hz.adjoint ht.star ψ hw)
  have hadj (g : Sections L H) : adj (T*Z) g = adj (Z*T) g := by
    apply bounded_ext a
    intro φ u C hu
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      mul_apply_eq_comp, mul_apply_eq_comp, hcheck φ u C hu]
  exact (ContinuousLinearMap.adjoint.injective (ContinuousLinearMap.ext hadj))

#print axioms commutes_all
end PacketData
end KiwiLean.R403.Transfer.Action
