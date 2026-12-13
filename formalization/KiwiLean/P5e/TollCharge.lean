import KiwiLean.P5e.Replacement
import KiwiLean.P5e.PathSize

/-! All translations are charged by comparing with the left endpoint
of the appropriate piece. No norm of a filler path appears alone. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d Real
noncomputable section

variable {N d : ℕ} (A : VectorD d →L[ℝ] Plane)

theorem projection_triangle (f g : WalkPath d) (t u : ↥unitInterval)
    (h : f t - f u = g t - g u) :
    ‖A (f t)‖ ≤ ‖A (f u)‖ + 2*mag A g := by
  have he : A (f t) = A (f u) + (A (g t)-A (g u)) := by
    rw [← map_sub,← h,map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans
    ((add_le_add (mag_point A g t) (mag_point A g u)).trans_eq (two_mul _).symm)))

theorem mag_charge (hn : 0 < N) (hs : 4 ≤ N) (b : Fin N)
    (f g : WalkPath d) (hf : f 0 = 0) (hg : Preserves b f g) :
    2*mag A f - mag A (segment hn b f) ≤ 8*mag A g := by
  obtain ⟨x,y,hg⟩ := hg
  have hl (t : ↥unitInterval) (ht : (N:ℝ)*(t:ℝ) ≤ b.val) : ‖A (f t)‖ ≤ 2*mag A g := by
    have hh := projection_triangle A f g t 0 (by
      rw [(hg t).1 ht,(hg 0).1 (by simp)]
      abel)
    simpa [hf] using hh
  have he (u : ↥unitInterval) : 2*‖A (f (blockTime hn b u))‖ ≤
      4*mag A g + mag A (segment hn b f) := by
    have h₀ := hl (blockTime hn b 0) (by
      change (N:ℝ)*(((b.val:ℝ)+0)/N) ≤ b.val
      rw [add_zero,mul_div_cancel₀ _ (by positivity)])
    let a := A (f (blockTime hn b 0))
    let z := A (f (blockTime hn b u))
    have hu := mag_point A (segment hn b f) u
    change ‖A (√(N:ℝ) • (f (blockTime hn b u)-f (blockTime hn b 0)))‖ ≤ _ at hu
    rw [map_smul,map_sub,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)] at hu
    have hq : (2:ℝ) ≤ √(N:ℝ) :=
      le_sqrt_of_sq_le (by norm_num; exact_mod_cast hs)
    have h₁ : 2*‖z-a‖ ≤ mag A (segment hn b f) :=
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans hu
    have h₂ : ‖z‖ ≤ ‖z-a‖ + ‖a‖ := by simpa using norm_add_le (z-a) a
    change ‖a‖ ≤ _ at h₀
    change 2*‖z‖ ≤ _
    linarith only [h₀,h₁,h₂]
  have hc : 0 ≤ mag A (segment hn b f) := mag_nonneg _ _
  have hp := mag_nonneg A g
  suffices hh : mag A f ≤ (8*mag A g + mag A (segment hn b f))/2 by linarith
  apply mag_le A (by positivity)
  intro t
  rcases le_total ((N:ℝ)*(t:ℝ)) (b.val:ℝ) with h | h
  · linarith only [hl t h,hc,hp]
  rcases le_total ((N:ℝ)*(t:ℝ)) ((b.val:ℝ)+1) with h' | h'
  · obtain ⟨u,rfl⟩ := blockTime_onto hn b (u := t) ⟨h,h'⟩
    linarith only [he u,hp]
  have hr : (b.val:ℝ)+1 ≤ N*(blockTime hn b 1:ℝ) := by
    change (b.val:ℝ)+1 ≤ (N:ℝ)*(((b.val:ℝ)+1)/N)
    rw [mul_div_cancel₀ _ (by positivity)]
  have hw := projection_triangle A f g t (blockTime hn b 1) (by
    rw [(hg t).2 h',(hg _).2 hr]
    abel)
  linarith only [he 1,hw]

def charge (hn : 0 < N) (b : Fin N) (f : WalkPath d) :=
  ⌈2*mag A f - mag A (segment hn b f)⌉₊

theorem charge_forced {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    (H : BrownianMesh X μ B) (hn : 0 < N) (hs : 4 ≤ N) (b : Fin N)
    (f : WalkPath d) (hf : f 0 = 0) (j : ℕ) (hj : j ≤ charge A hn b f) :
    f ∈ (childSplit H hn b).outside (shell A j) :=
  fun z _ ↦ hj.trans (Nat.ceil_mono (mag_charge A hn hs b f _ hf (replacement hn b f z hf)))

#print axioms charge_forced
end
end KiwiLean.P5e.Pieces