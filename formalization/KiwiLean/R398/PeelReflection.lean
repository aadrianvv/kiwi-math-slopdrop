import KiwiLean.R398.PeelTransport

/-!
# Reflection at zero and the first passage of the low-angle cutoff

A prefix either stays at angles below 32u or admits a suffix
starting in [32u,33u]. The suffix is covered by the transport
estimate. This yields a uniform bound independent of the later
choice of occupation-layer width K.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Transport

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

variable {u v b t : ℝ} (h : Transport u v b t)
include h

theorem suffix (initial : v ≤ 32*u) :
    b ≤ 32*u ∨ ∃ a s : ℝ, a ∈ Icc (32*u) (33*u) ∧ s ≤ t ∧ Transport u a b s := by
  induction h with
  | start => exact Or.inl initial
  | @next a b t δ prev step ih =>
    rcases ih with low|⟨c,s,range,le,rest⟩
    · rcases le_total b (32*u) with lo|hi
      · exact Or.inl lo
      · exact Or.inr ⟨b,0,⟨hi,by linarith only [low,(abs_le.mp step.jump).2]⟩,
          add_nonneg prev.elapsed step.elapsed,.start⟩
    · exact Or.inr ⟨c,s+δ,range,add_le_add_left le _,rest.next step⟩

theorem upper (up : 0 < u) (small : u ≤ 1/100) (time : t ≤ 2*u^2) (initial : v ≤ 32*u) :
    b ≤ 34*u := by
  rcases h.suffix initial with low|⟨a,s,⟨l,r⟩,le,rest⟩
  · linarith
  · have far : 32*u ≤ distEnd a := le_min l (by linarith only [r,small,two_le_pi])
    linarith only [r,(abs_le.mp (rest.far_motion up far (le.trans time))).2]

theorem low (up : 0 < u) (small : u ≤ 1/100) (time : t ≤ 2*u^2) (initial : v ≤ 1/3) :
    b ≤ 1/2 := by
  rcases le_total v (32*u) with lo|hi
  · linarith only [h.upper up small time lo,small]
  · have far : 32*u ≤ distEnd v := le_min hi (by linarith only [initial,small,two_le_pi])
    linarith only [initial,small,(abs_le.mp (h.far_motion up far time)).2]

theorem left (up : 0 < u) (small : u ≤ 1/100) (time : t ≤ 2*u^2) (initial : v ≤ 1/3) :
    v ≤ b := by
  induction h with
  | start => exact le_rfl
  | @next a b t δ prev step ih =>
    have early : t ≤ 2*u^2 := by linarith only [time,step.elapsed]
    exact (ih early).trans (step.left small (prev.low up small early initial))

theorem motion (up : 0 < u) (small : u ≤ 1/100) (time : t ≤ 2*u^2) (vp : 0 ≤ v)
    (gap : 32*u ≤ 2*π-v) : |b-v| ≤ 34*u := by
  rcases le_total v (32*u) with lo|hi
  · have near : v ≤ 1/3 := by linarith only [lo,small]
    rw [abs_of_nonneg (sub_nonneg.mpr (h.left up small time near))]
    linarith only [h.upper up small time lo,vp]
  · exact (h.far_motion up (le_min hi gap) time).trans (by linarith)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Transport
