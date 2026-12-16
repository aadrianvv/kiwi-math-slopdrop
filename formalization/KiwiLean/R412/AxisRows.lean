import KiwiLean.R412.DirectionalClock
import KiwiLean.R412.CoreSystem

/-!
# R412: the observable data for a directional row block

Only coarse positions, sites, paired edges and forced zeros are
given. In particular no hidden target coordinate or target length
is used to describe these rows. Derive a genuine chain, its signs
and its support-restricted payment from the row inequalities.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

structure Ruler (X : Type*) (n : ℕ) (D : ℝ) where
  left : X
  right : X
  ρ : X → ℝ
  site : Fin (n+1) → X
  paired : SimpleGraph X
  tied : X → X → Prop
  norm : ℝ
  norm_ge : 1 ≤ norm
  hd : 0 < D
  first : site 0 = left
  last : site (Fin.last n) = right
  origin : ρ left = 0
  bounds : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ ρ right
  steps : ∀ i : Fin n,
    0 ≤ ρ (site i.succ) - ρ (site i.castSucc) ∧ ρ (site i.succ) - ρ (site i.castSucc) ≤ 64*D
  gaps : n ≤ 1 ∨ ∀ i : Fin n, 32*D ≤ ρ (site i.succ) - ρ (site i.castSucc)

variable {X I : Type*} {n : ℕ} {D : ℝ}

@[instance_reducible] def MetricRows.space {d : X → X → ℝ} (h : MetricRows d) :
    PseudoMetricSpace X where
  dist := d
  dist_self := h.diag
  dist_comm := h.sym
  dist_triangle := h.tri

namespace Ruler

variable (R : Ruler X n D)

def before (x y : X) := x = R.left ∨ y = R.right ∨ R.ρ x+10*D < R.ρ y

structure DistRows (f : X → X → ℝ) (s : ℝ) : Prop where
  metric : MetricRows f
  cap : ∀ x y, f x y ≤ 1
  edge : ∀ x y, R.paired.Adj x y → f x y ≤ 1/s
  zero : ∀ x y, R.tied x y → f x y = 0
  ordered : ∀ x y z, R.before x y → R.before y z → max (f x y) (f y z) ≤ f x z

structure ScalarRows (f : X → X → ℝ) (s : ℝ) (a : X) (v : X → ℝ) : Prop where
  bound : ∀ x, |v x| ≤ f a x
  neg : ∀ x, R.before x a → v x = -f a x
  pos : ∀ x, R.before a x → v x = f a x
  jump : ∀ x y, |v x - v y| ≤ 2*f x y
  mono : ∀ x y, R.before x y → v x ≤ v y
  edge : ∀ x y, R.paired.Adj x y → |v x - v y| ≤ 1/s

structure Legal (A : Family I X) (f : X → X → ℝ) (v : Fin (n+1) → X → ℝ) (s K : ℝ) :
    Prop where
  dist : R.DistRows f s
  scalar : ∀ j, R.ScalarRows f s (R.site j) (v j)
  pay : ∀ j, ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (v j) ≤ 2*K

namespace Legal

variable {R} {A : Family I X} {f : X → X → ℝ} {v : Fin (n+1) → X → ℝ} {s K : ℝ}
  (h : R.Legal A f v s K)

def chain : Chain X n D where
  raw := ⟨v,R.left,R.right,R.norm,R.norm_ge,
    fun j _ => (h.scalar j).mono _ _ (.inl rfl),fun j _ => (h.scalar j).mono _ _ (.inr (.inl rfl))⟩
  ρ := R.ρ
  site := R.site
  metric := h.dist.metric.space
  unit_pos := R.hd
  first := R.first
  last := R.last
  origin := R.origin
  bounds := R.bounds
  steps := R.steps
  gaps := R.gaps
  ordered _ _ _ hl hr := h.dist.ordered _ _ _ (.inr (.inr hl)) (.inr (.inr hr))
  signed_left j _ h' := (h.scalar j).neg _ (.inr (.inr h'))
  signed_right j _ h' := (h.scalar j).pos _ (.inr (.inr h'))
  increasing j _ _ h' := (h.scalar j).mono _ _ (.inr (.inr h'))

theorem signs : h.chain.Signs := by
  constructor
  · intro y
    change v 0 y = f R.left y
    simpa only [R.first] using (h.scalar 0).pos y (.inl R.first)
  · intro y
    change v (Fin.last n) y = -f R.right y
    simpa only [R.last] using (h.scalar (Fin.last n)).neg y (.inr (.inl R.last))
  · exact fun j => (h.scalar j).jump

theorem payable : h.chain.Payable A K := h.pay

end Legal
end Ruler
end KiwiLean.R412.Adaptive
