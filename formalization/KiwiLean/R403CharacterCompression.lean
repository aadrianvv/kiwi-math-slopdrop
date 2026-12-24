import KiwiLean.R403CharacterTruncation

/-! Extend the bounded-vector compression identity to the full character
projection. The two multiplications are the actual bounded operators on L². -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace Topology
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (a : Action E μ) (t : I → E) (s : J → E)

local notation "H" => Lp ℂ 2 μ

theorem character_multiplier_pairing {b : H} {z : E} (hb : b ∈ normalSpace a t 0)
    {M M' : H →L[ℂ] H}
    (hm : ∀ g : H, ∀ᵐ ω ∂μ, M g ω = b ω * g ω)
    (hm' : ∀ g : H, ∀ᵐ ω ∂μ,
      M' g ω = ((normalSpace a (Sum.elim t s) 0).starProjection b : H) ω * g ω)
    {f g : H} (hf : f ∈ normalSpace a s z) (hg : g ∈ normalSpace a s z) :
    ⟪f, M g⟫ = ⟪f, M' g⟫ := by
  have eq (n : ℕ) : ⟪trunc f n, M (trunc g n)⟫ = ⟪trunc f n, M' (trunc g n)⟫ :=
    bounded_invariant_multiplier_compression a t s (Nat.cast_nonneg n)
      (trunc_bounded f n) (trunc_bounded g n)
      (trunc_mem_character a s hf n) (trunc_mem_character a s hg n)
      hb (hm _) (hm' _)
  have h₁ : Tendsto (fun n ↦ ⟪trunc f n, M (trunc g n)⟫) atTop (𝓝 ⟪f,M g⟫) :=
    (tendsto_trunc f).inner (M.continuous.continuousAt.tendsto.comp (tendsto_trunc g))
  have h₂ : Tendsto (fun n ↦ ⟪trunc f n, M' (trunc g n)⟫) atTop (𝓝 ⟪f,M' g⟫) :=
    (tendsto_trunc f).inner (M'.continuous.continuousAt.tendsto.comp (tendsto_trunc g))
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n ↦ (eq n).symm))

theorem character_multiplier_compression {b : H} {z : E} (hb : b ∈ normalSpace a t 0)
    {M M' : H →L[ℂ] H}
    (hm : ∀ g : H, ∀ᵐ ω ∂μ, M g ω = b ω * g ω)
    (hm' : ∀ g : H, ∀ᵐ ω ∂μ,
      M' g ω = ((normalSpace a (Sum.elim t s) 0).starProjection b : H) ω * g ω)
    [CompleteSpace (normalSpace a s z)] :
    let P := (normalSpace a s z).starProjection
    P ∘L M ∘L P = P ∘L M' ∘L P := by
  let V := normalSpace a s z
  let P := V.starProjection
  ext g : 1
  change P (M (P g)) = P (M' (P g))
  apply ext_inner_left ℂ
  intro f
  rw [← Submodule.inner_starProjection_left_eq_right, ← Submodule.inner_starProjection_left_eq_right]
  exact character_multiplier_pairing a t s hb hm hm'
    (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)

#print axioms character_multiplier_compression

end KiwiLean.R403.Transfer.Action
