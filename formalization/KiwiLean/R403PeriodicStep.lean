import KiwiLean.R403PeriodicCopy
import KiwiLean.R403EdgeErosion

/-! # The finite-difference equation on a convex body

For a compact convex Σ, the overlap of Ω = Σ + [0,v] with Ω − v
is precisely Σ. Hence every intermediate integral shift on the
line between x and x + n v is permitted. The a.e. one-step equation
is therefore equivalent to periodicity on all translated overlaps.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal lp Classical Topology Pointwise

noncomputable section
namespace KiwiLean.R403.Riesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} {A Ω : Set E}

private theorem line_convex (hc : Convex ℝ A) (x v : E) :
    Convex ℝ {t : ℝ | x + t • v ∈ A} := by
  simpa only [preimage, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm _ x]
    using hc.affine_preimage (AffineMap.lineMap x (x + v))

theorem overlap (hc : Convex ℝ A) (hΩ : Ω = A + segment ℝ (0:E) v) (x : E) :
    x ∈ A ↔ x ∈ Ω ∧ x+v ∈ Ω := by
  rw [hΩ]
  constructor
  · intro hx
    exact ⟨⟨x, hx, 0, left_mem_segment ℝ _ _, add_zero _⟩,
      ⟨x, hx, v, right_mem_segment ℝ _ _, rfl⟩⟩
  · rintro ⟨⟨y, hy, u, hu, he⟩, ⟨z, hz, w, hw, he'⟩⟩
    rw [segment_eq_image] at hu hw
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hw
    simp only [smul_zero, zero_add] at he he'
    have h₁ : x + (-a) • v ∈ A := by rw [← he, neg_smul, add_neg_cancel_right]; exact hy
    have h₂ : x + (1-b) • v ∈ A := by
      rw [sub_smul, one_smul, ← add_sub_assoc, ← he', add_sub_cancel_right]
      exact hz
    have h := (line_convex hc x v).ordConnected.out h₁ h₂
      (show (0:ℝ) ∈ Icc (-a) (1-b) from ⟨neg_nonpos.mpr ha.1, sub_nonneg.mpr hb.2⟩)
    simpa using (show x + (0:ℝ) • v ∈ A from h)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddRightInvariant]

private theorem positive_shifts (hA : MeasurableSet A) (hΩ : MeasurableSet Ω)
    (hc : Convex ℝ Ω) (h : ∀ x, x ∈ A ↔ x ∈ Ω ∧ x+v ∈ Ω)
    {f : E → ℂ} (hf : ∀ᵐ x ∂μ.restrict A, f (x+v) = f x) (n : ℕ) :
    ∀ᵐ x ∂μ.restrict Ω, x+n • v ∈ Ω → f (x+n • v) = f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih, ae_add_mem hA hf (n • v) Ω, ae_restrict_mem hΩ] with x hx he hx'
    intro hn
    have hprev : x+n • v ∈ Ω := by
      have h₀ : x + (0:ℝ) • v ∈ Ω := by simpa
      have h₁ : x + ((n+1:ℕ):ℝ) • v ∈ Ω := by simpa only [Nat.cast_smul_eq_nsmul] using hn
      have h' := (line_convex hc x v).ordConnected.out h₀ h₁
        (show (n:ℝ) ∈ Icc 0 ((n+1:ℕ):ℝ) by simp)
      simpa only [Nat.cast_smul_eq_nsmul] using (show x + (n:ℝ) • v ∈ Ω from h')
    rw [succ_nsmul, ← add_assoc] at hn ⊢
    exact (he ((h _).mpr ⟨hprev, hn⟩)).trans (hx hprev)

theorem step_iff_periodic (hA : MeasurableSet A) (hΩ : MeasurableSet Ω)
    (hc : Convex ℝ Ω) (h : ∀ x, x ∈ A ↔ x ∈ Ω ∧ x+v ∈ Ω) (f : E → ℂ) :
    (∀ᵐ x ∂μ.restrict A, f (x+v) = f x) ↔ PeriodicOn μ Ω v f := by
  constructor
  · intro hf n
    have hn := positive_shifts hA hΩ hc h hf n.natAbs
    rcases le_total 0 n with hpos | hneg
    · simpa only [← natCast_zsmul, Int.natCast_natAbs, abs_of_nonneg hpos] using hn
    · have h' := ae_add_mem hΩ hn (n • v) Ω
      simp only [← natCast_zsmul, Int.natCast_natAbs, abs_of_nonpos hneg] at h'
      filter_upwards [h', ae_restrict_mem hΩ] with x hx hm
      intro hx'
      simp only [neg_smul, add_neg_cancel_right, hm, true_implies] at hx
      exact (hx hx').symm
  · intro hf
    have hsub : A ⊆ Ω := fun x hx => ((h x).mp hx).1
    filter_upwards [ae_mono (Measure.restrict_mono_set μ hsub) (hf 1), ae_restrict_mem hA]
      with x hx hm
    rw [one_smul] at hx
    exact hx ((h x).mp hm).2

end KiwiLean.R403.Riesz

