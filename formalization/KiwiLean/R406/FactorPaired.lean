import KiwiLean.R406.FactorPair

/-! Enumeration of the radial parameters of paired zeros. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

structure Paired (u : ℂ) where
  f : ℂ → ℂ
  unit : ‖u‖ = 1
  side : 0 < u.im
  right : 0 < u.re
  diff : Differentiable ℂ f
  symm : ∀ z, f (conj z) = conj (f z)
  rays : ∀ z, f z = 0 → ∃ t : ℝ, 0 < t ∧ (z = u*t ∨ z = conj u*t)
  many : Set.Infinite {z | f z = 0}

namespace Paired
variable {u : ℂ} (G : Paired u)

theorem origin : G.f 0 ≠ 0 := by
  intro h
  obtain ⟨t,p,e⟩ := G.rays 0 h
  have ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [G.unit];exact one_ne_zero)
  simp [ne,p.ne'] at e

theorem nearest : ∃ t : ℝ, 0 < t ∧ G.f (u*t) = 0 ∧ ∀ z, G.f z = 0 → t ≤ ‖z‖ := by
  obtain ⟨w,hw⟩ := G.many.nonempty
  have hc := (isCompact_closedBall (0:ℂ) ‖w‖).inter_right
    (isClosed_eq G.diff.continuous (continuous_const (y := (0:ℂ))))
  obtain ⟨v,⟨-,hv⟩,hmin⟩ := hc.exists_isMinOn
    ⟨w,mem_closedBall_zero_iff.mpr le_rfl,hw⟩ continuous_norm.continuousOn
  obtain ⟨t,p,e⟩ := G.rays v hv
  have a : ‖v‖ = t := by
    rcases e with rfl|rfl <;> simp [G.unit,Real.norm_eq_abs,abs_of_pos p]
  refine ⟨t,p,?_,fun z hz => ?_⟩
  · rcases e with rfl|rfl
    · exact hv
    · have h := G.symm (conj u * t)
      change G.f (conj u * t) = 0 at hv
      simpa [hv] using h
  · have small : ∀ y, ‖y‖ ≤ ‖w‖ → G.f y = 0 → t ≤ ‖y‖ := by
      intro y hy he
      rw [←a]
      exact hmin ⟨mem_closedBall_zero_iff.mpr hy,he⟩
    rcases le_total ‖z‖ ‖w‖ with h|h
    · exact small z h hz
    · exact (small w le_rfl hw).trans h

def radius : ℝ := G.nearest.choose

theorem pos : 0 < G.radius := G.nearest.choose_spec.1
theorem zero : G.f (u*G.radius) = 0 := G.nearest.choose_spec.2.1
theorem lower (z : ℂ) (h : G.f z = 0) : G.radius ≤ ‖z‖ := G.nearest.choose_spec.2.2 z h

theorem remove : ∃ T : Paired u, ∀ z, G.f z = pair (u*G.radius) z * T.f z := by
  let w := u * G.radius
  have p := G.pos
  have s := G.side
  have ip : 0 < w.im := by simp [w]; exact mul_pos s p
  have ne : w ≠ 0 := by intro e; rw [e,zero_im] at ip;exact lt_irrefl _ ip
  have n : conj w ≠ w := by
    intro e
    have h := congrArg Complex.im e
    rw [conj_im] at h; linarith
  obtain ⟨k,d,e,r⟩ := split_pair G.diff G.symm ne n G.zero
  refine ⟨⟨k,G.unit,G.side,G.right,d,r,?_,?_⟩,e⟩
  · intro z hz
    exact G.rays z (by rw [e,hz,mul_zero])
  · apply (G.many.sdiff (Set.finite_singleton (conj w) |>.insert w)).mono
    intro z hz
    have h : G.f z = 0 := hz.1
    rw [e,pair] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    have cn : conj w ≠ 0 := by simpa using ne
    intro a
    apply hz.2
    simpa [mul_eq_zero,sub_eq_zero,eq_comm (a := (1:ℂ)),div_eq_iff ne,div_eq_iff cn] using a

end Paired
end Fold
end KiwiLean.R406
