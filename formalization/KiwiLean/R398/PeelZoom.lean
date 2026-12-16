import KiwiLean.R398.PeelExchangeOrder

/-!
# Small physical tile exchange yields an analytic transition

The quotient, logarithm branch, mass, support, clock and signed tip
motion are all derived. No stochastic coupling of exit distributions
and no distortion estimate for the composite are assumed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Zoom {V W : Set Site} (D : Pointed V) (E : Pointed W)
    (p : Site) (u δ : ℝ) extends Exchange D E p where
  r : ℝ
  rp : 0 ≤ r
  tiny : Small r (u/100)
  diameter : D.Mesh r
  elapsed : δ = log (radius V) - log (radius W)

namespace Zoom

variable {V W : Set Site} {p : Site} {D : Pointed V} {E : Pointed W}
    {u δ : ℝ} (Z : Zoom D E p u δ)

theorem small : Z.r ≤ 1/100 := Z.tiny.le.trans Z.tiny.tiny

theorem rs : Z.r < 1 := by linarith only [Z.small]

include Z

theorem clock : δ ≤ u^2 := by
  have cmp := Z.toExchange.lower Z.diameter Z.rp Z.rs
  have le := (log_late D.toDiskMap.pos Z.rp (by linarith only [Z.small]) cmp).2
  rw [Z.elapsed]
  linarith only [le,Z.tiny.quadratic,sq_nonneg u]

theorem center : deriv (D.change E) 0 = Complex.exp (-(δ:ℂ)) := by
  rw [D.change_deriv,← Complex.ofReal_neg,← Complex.ofReal_exp,Z.elapsed,neg_sub,
    exp_sub,exp_log E.toDiskMap.pos,exp_log D.toDiskMap.pos]

theorem support {t : ℝ} (mem : t ∈ Ioc (-π) π) (small : ‖D.change E (direction t)‖ < 1) :
    |t| ≤ u := by
  have bound := (Z.toExchange.matching Z.diameter Z.rp Z.rs).replaced Z.tiny
    (abs_le.mpr ⟨mem.1.le,mem.2⟩) (Z.toExchange.close Z.diameter (Z.toExchange.replaced small))
  linarith only [bound,Z.tiny.pos]

def transition : Transition u δ where
  g := (Z.toExchange.move Z.diameter Z.rp Z.rs).g
  regular := (Z.toExchange.move Z.diameter Z.rp Z.rs).smooth
  slit := (Z.toExchange.matching Z.diameter Z.rp Z.rs).slit Z.tiny
  center := by
    change dslope (D.change E) 0 0 = _
    rw [dslope_same,Z.center]
  image t := ((Z.toExchange.move Z.diameter Z.rp Z.rs).size t).trans_le
    (D.change_boundary E Z.toExchange.sub t)
  support t mem hit := Z.support mem
    (((Z.toExchange.move Z.diameter Z.rp Z.rs).size t).symm.trans_lt hit)
  clock := Z.clock
  tip := D.step E
  step := by linarith only [Z.toExchange.tip_step Z.diameter Z.rp Z.tiny,Z.tiny.pos]

theorem value (z : ℂ) : Z.transition.F z = D.change E z :=
  (Z.toExchange.move Z.diameter Z.rp Z.rs).factor z

theorem on_tile {t : ℝ} (inside : ‖Z.transition.g (ray t)‖ < 1) :
    D.physical E t ∈ tile p :=
  Z.toExchange.replaced (((Z.toExchange.move Z.diameter Z.rp Z.rs).size t).symm.trans_lt inside)

theorem outside {a : ℝ} (far : D.physical E a ∉ tile p) : Z.transition.Outside a := by
  obtain ⟨η,pos,le⟩ := D.off E far
  exact ⟨η,pos,fun t _ hit => le t (Z.on_tile hit)⟩

end Zoom
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
