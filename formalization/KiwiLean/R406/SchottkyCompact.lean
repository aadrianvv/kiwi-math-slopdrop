import KiwiLean.R406.SchottkyLocal

/-! Local estimates in logarithmic coordinates give a uniform estimate on every compact family of directions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


def Controlled (g : ℂ → ℂ) (s : Set ℝ) : Prop :=
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ x : ℝ, 0 ≤ x → ∀ θ ∈ s,
    ‖g (rot θ * ↑(Real.exp x))‖ ≤ Real.exp (B * Real.exp (c*x))

theorem Controlled.local_estimate {g F : ℂ → ℂ} {b θ : ℝ} (bp : 0 < b) (h : Band F)
    (bound : ∀ z, ‖g (point θ b z)‖ ≤ 1 + ‖F z‖) :
    Controlled g (ball θ (b/2)) := by
  obtain ⟨B,hB,H⟩ := h.growth
  refine ⟨B,speed/b,hB,div_pos speed_pos bp,fun x xp t ht => ?_⟩
  let z : ℂ := ↑(x/b) + anchor ((t-θ)/b)
  have hy : |(t-θ)/b| ≤ 1/2 := by
    rw [abs_div,abs_of_pos bp,div_le_iff₀ bp]
    rw [mem_ball,Real.dist_eq] at ht
    linarith
  have E := (bound z).trans (H _ (div_nonneg xp bp.le) _ hy)
  have e : point θ b z = rot t * ↑(Real.exp x) := by
    rw [point_eq]
    simp only [z,add_im,ofReal_im,zero_add,anchor_im,add_re,ofReal_re,anchor_re,add_zero,
      mul_div_cancel₀ _ bp.ne',add_sub_cancel]
  rwa [e,show speed*(x/b) = speed/b*x by ring] at E

theorem Controlled.compact {g : ℂ → ℂ} {s : Set ℝ} (k : IsCompact s)
    (l : ∀ θ ∈ s, ∃ t ∈ 𝓝[s] θ, Controlled g t) : Controlled g s := by
  refine k.induction_on (p:=Controlled g) ⟨1,1,zero_lt_one,zero_lt_one,
    fun _ _ _ e => False.elim e⟩ ?_ ?_ l
  · rintro u v uv ⟨B,c,p,q,H⟩
    exact ⟨B,c,p,q,fun x xp θ h => H x xp θ (uv h)⟩
  rintro u v ⟨B,c,bp,cp,H⟩ ⟨D,a,dp,ap,K⟩
  refine ⟨B+D,c+a,by positivity,by positivity,fun x xp θ h => ?_⟩
  rcases h with m|m
  · apply (H x xp θ m).trans
    gcongr <;> linarith
  apply (K x xp θ m).trans
  gcongr <;> linarith

end Schottky
end KiwiLean.R406
