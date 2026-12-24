import KiwiLean.R404.PivotalLogChord

/-! # Transport of all six angular chords

The hypotheses on angular motion are exactly the exit and transport
rules of the Cardy exploration. We allow all separations down to 1/L. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real Set KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel KiwiLean.R398.Arm.Transform.Stop.Cardy

structure Wide (L : ℝ) (z : Triple) : Prop where
  tip : ∀ i, 1/L ≤ distEnd (z i)
  first : 1/L ≤ distEnd (z 1-z 0)
  last : 1/L ≤ distEnd (z 2-z 1)
  outer : 1/L ≤ distEnd (z 2-z 0)

structure ArcMove (L u : ℝ) (z y : Triple) (w t : ℝ) : Prop where
  pos : 1 ≤ L
  up : 0 < u
  thin : 100*L*u ≤ 1
  wide : Wide L z
  exit : Exit u w t
  marks : ∀ i, Transport u (z i) (y i+w) t

variable {L u : ℝ} {z y : Triple} {w t : ℝ}

theorem Wide.apart (h : Wide L z) (pos : 1 ≤ L) : Apart z := by
  have lp := zero_lt_one.trans_le pos
  have pos' {x : ℝ} (f : 1/L ≤ distEnd x) : 0 < chord x :=
    KiwiLean.R398.Arm.Transform.Radial.sine_pos (angle_interior (by positivity) f)
  exact ⟨pos' (h.tip _),pos' (h.tip _),pos' (h.tip _),pos' h.first,pos' h.last,pos' h.outer⟩

namespace ArcMove
variable (h : ArcMove L u z y w t)
include h

theorem tp : 0 ≤ t := (h.marks 0).elapsed

theorem gap : 32*u ≤ 1/L := by
  have lp := zero_lt_one.trans_le h.pos
  rw [le_div_iff₀ lp]
  linarith only [h.thin,mul_pos lp h.up]

theorem coordinate (i : Fin 3) :
    |y i-z i| ≤ 3*u ∧ |y i-z i+w| ≤ 16*L*u^2 ∧
    |y i-z i+w-slope (z i)*t| ≤ 768*L^2*u^3 := by
  have lp := zero_lt_one.trans_le h.pos
  have v := h.exit.bounds.2
  obtain ⟨s,e⟩ := (h.marks i).far h.up h.gap (h.wide.tip i) v
  have a := (h.marks i).far_motion h.up (h.gap.trans (h.wide.tip i)) v
  rw [← div_eq_mul_one_div,div_le_iff₀ lp] at s
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    show Peel.kernel (z i) = slope (z i) from rfl] at e
  rw [show y i-z i+w = y i+w-z i by ring]
  refine ⟨?_,?_,?_⟩
  · have c := abs_sub (y i+w-z i) w
    rw [show y i+w-z i-w = y i-z i by ring] at c
    linarith only [c,a,h.exit.bounds.1]
  · linarith only [s,mul_le_mul_of_nonneg_right v lp.le]
  linarith only [e,mul_le_mul_of_nonneg_right v (show 0 ≤ u*L^2 from
    mul_nonneg h.up.le (sq_nonneg _))]

theorem tip (i : Fin 3) : ChordStep L u (z i) (y i) (-w) (field z i) t := by
  obtain ⟨a,b,c⟩ := h.coordinate i
  have lp := zero_lt_one.trans_le h.pos
  have up := h.up
  exact ⟨h.wide.tip i,by linarith only [a,up],by rw [abs_neg]; exact h.exit.bounds.1,
    by rw [sub_neg_eq_add]; linarith only [b,show 0 < L*u^2 by positivity],
    by rw [sub_neg_eq_add]; change |y i-z i+w-slope (z i)*t| ≤ _
       linarith only [c,show 0 < L^2*u^3 by positivity]⟩

theorem pair (i j : Fin 3) (far : 1/L ≤ distEnd (z j-z i)) :
    ChordStep L u (z j-z i) (y j-y i) 0 (field z j-field z i) t := by
  obtain ⟨a,b,c⟩ := h.coordinate i
  obtain ⟨d,e,f⟩ := h.coordinate j
  refine ⟨far,?_,by rw [abs_zero]; linarith only [h.up],?_,?_⟩
  · rw [show y j-y i-(z j-z i) = y j-z j-(y i-z i) by ring]
    linarith only [abs_sub (y j-z j) (y i-z i),a,d]
  · rw [sub_zero,show y j-y i-(z j-z i) = y j-z j+w-(y i-z i+w) by ring]
    linarith only [abs_sub (y j-z j+w) (y i-z i+w),b,e]
  change |y j-y i-(z j-z i)-0-(slope (z j)-slope (z i))*t| ≤ _
  rw [show y j-y i-(z j-z i)-0-(slope (z j)-slope (z i))*t =
    y j-z j+w-slope (z j)*t-(y i-z i+w-slope (z i)*t) by ring]
  linarith only [c,f,abs_sub (y j-z j+w-slope (z j)*t) (y i-z i+w-slope (z i)*t)]

set_option maxHeartbeats 800000 in
theorem log_expansion :
    |logMass y - logMass z + k z*w - motion z (field z)*t + cost z*w^2/2| ≤
      100000 * L^3 * u^3 := by
  have tip' (i : Fin 3) := abs_le.mp ((h.tip i).expansion h.pos h.up h.thin)
  have pair' (i j : Fin 3) (far : 1/L ≤ distEnd (z j-z i)) :=
    abs_le.mp ((h.pair i j far).expansion h.pos h.up h.thin)
  obtain ⟨a,b⟩ := tip' 0
  obtain ⟨c,d⟩ := tip' 1
  obtain ⟨e,f⟩ := tip' 2
  obtain ⟨g,i⟩ := pair' 0 1 h.wide.first
  obtain ⟨j,l⟩ := pair' 1 2 h.wide.last
  obtain ⟨m,n⟩ := pair' 0 2 h.wide.outer
  simp only [logMass,motion,k,cost,B,C,D,show field z = fun i => slope (z i) from rfl] at *
  apply abs_le.mpr
  constructor <;> linarith only [a,b,c,d,e,f,g,i,j,l,m,n]

end ArcMove
#print axioms ArcMove.log_expansion
end KiwiLean.R404.Triangular.PivotalAngle
