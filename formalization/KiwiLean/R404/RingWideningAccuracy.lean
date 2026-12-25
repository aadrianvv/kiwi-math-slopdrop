import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Squeezing all intermediate paint sizes before taking the mesh limit

The probe is ordered in its paint, not necessarily in its other parameters.
The inner cutoff and lattice thresholds retain exactly their nested order.
Only the two fixed dilation factors are tested before a possibly data-dependent
intermediate observation is chosen on the actual mesh. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Filter
open scoped Topology

theorem widening_accuracy {X P : Type*} [Preorder P] (valid : ℝ → X → Prop)
    (read : ℝ → ℝ → X → P → ℝ) (base : ℝ → ℝ → X → P) (f : X → ℝ)
    (ordered : ∀ᶠ n : ℝ in atTop, ∀ e x, valid n x → Monotone (read e n x))
    (accurate : ∀ e : ℝ, 0 < e → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
        ∀ᶠ n : ℝ in atTop, ∀ x, valid n x → |read r n x (base s n x)-f x| ≤ e)
    {b : ℝ} (bp : 0 < b) :
    ∀ e : ℝ, 0 < e → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ n : ℝ in atTop,
      ∀ x, valid n x → ∀ y : P, base s n x ≤ y → y ≤ base (b*s) n x →
        |read r n x y - f x| ≤ e := by
  intro e ep
  have dil : Tendsto (fun s : ℝ => b*s) (𝓝[>]0) (𝓝[>]0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,mul_zero] using
        ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) _) |>.mono_left nhdsWithin_le_nhds).const_mul b
    apply (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).mono
    exact fun _ h => mul_pos bp h
  filter_upwards [accurate e ep,dil.eventually (accurate e ep)] with s lo hi
  filter_upwards [lo,hi] with r lf hf
  filter_upwards [lf,hf,ordered] with n a z mono
  intro x v y lower upper
  have p := mono r x v lower
  have q := mono r x v upper
  have l := (abs_le.mp (a x v)).1
  have h := (abs_le.mp (z x v)).2
  exact abs_le.mpr ⟨by linarith only [l,p],by linarith only [q,h]⟩

#print axioms widening_accuracy
end KiwiLean.R404.RingTransfer
