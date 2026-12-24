import KiwiLean.R412.LabelDiameter
import KiwiLean.R412.ChartDensity

/-!
# R412: restricted labels and the actual profile data of one edge-net

The chart need only supply a minimizing lift for comparison on the
support. Both long and internal edges are included. No bound on a
quotient oscillation or an exceptional mass is part of the input.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Threshold

structure Lane (X : Type*) where
  support : Finset X
  J : Type
  [fin : Fintype J]
  raw : RawNet X J
  D : ℝ
  ε : ℝ
  order : AnchorOrder raw D ε
  s : ℝ
  hs : 0 < s

attribute [instance] Lane.fin

namespace Lane

variable {X I : Type*} (P : Lane X) (A : Family I X) (K b : ℝ)

def clipped : Family I X where
  labels := A.labels
  mass := A.mass
  points i := A.points i ∩ P.support
  nonnegative := A.nonnegative

def net := (P.clipped A).net P.raw P.hs.le P.order.scale_pos K

def spread (i : I) := max (oscillation ((P.clipped A).points i) (P.net A K).gamma)
  (peak univ fun j => oscillation ((P.clipped A).points i) ((P.net A K).beta j))

def exceptional (i : I) := (P.net A K).period/2 <
  oscillation ((P.clipped A).points i) (P.net A K).gamma

inductive Linked (π : PseudoMetricSpace X) : Prop where
  | mk {B L : Type} [Fintype L] [DecidableEq L] {G : Atlas X B L} (S : StarData G)
      (carried : (P.net A K).Carried S b P.support)
      (lift : ∀ x y, ∃ p, G.path x y p ∧ S.localMetric.chart.cost x y p ≤ pdist π x y)

structure Valid (π : PseudoMetricSpace X) (C e : ℝ) : Prop where
  link : P.Linked A K b π
  scale : e ≤ P.ε
  norm : P.raw.norm ≤ C
  budget : ∀ j, ∑ i ∈ A.labels, A.mass i * oscillation ((P.clipped A).points i) (P.raw.value j) ≤ 2*K
  span : ∃ Δ : ℝ, 1 ≤ Δ ∧ 1000000*Δ ≤ P.raw.norm ∧
    ∀ i ∈ A.labels, ∀ x ∈ (P.clipped A).points i, ∀ y ∈ (P.clipped A).points i,
      P.order.ρ y - P.order.ρ x ≤ 200*Δ*P.D

variable {P A K b} {π : PseudoMetricSpace X} {C e r : ℝ} {x y : X} {i : I}

theorem Linked.compare (H : P.Linked A K b π) (hb : 0 ≤ b)
    (hx : x ∈ P.support) (hy : y ∈ P.support) (hd : pdist π x y ≤ r) :
    (P.net A K).comparison x y (b*r) := by
  cases H with
  | mk S hc hl =>
    obtain ⟨p,hp,he⟩ := hl x y
    exact (P.net A K).comparison_on_chart hb hc hx hy hp (he.trans hd)

theorem spread_witness (hr : 0 < r) (he : r ≤ P.spread A K i) :
    (∃ j, r ≤ oscillation ((P.clipped A).points i) ((P.net A K).beta j)) ∨
      r ≤ oscillation ((P.clipped A).points i) (P.net A K).gamma := by
  rcases le_max_iff.mp he with he|he
  · exact .inr he
  obtain ⟨j,_,hj⟩ := peak_witness hr he
  exact .inl ⟨j,hj⟩

theorem Valid.no_wrap (H : P.Valid A K b π C e) (hb : 1 ≤ b) (hi : ¬P.exceptional A K i)
    (hr : 0 ≤ r) (hd : ∀ x ∈ A.points i, ∀ y ∈ A.points i, pdist π x y ≤ r) :
    P.spread A K i ≤ 2*C*(b*r) := by
  have hn := P.raw.norm_ge.trans H.norm
  have ha := zero_le_one.trans hb
  have hp := mul_nonneg ha hr
  have ht := le_mul_of_one_le_left hp (show 1 ≤ 2*C by linarith)
  have hc (x : X) (hx : x ∈ (P.clipped A).points i)
      (y : X) (hy : y ∈ (P.clipped A).points i) :=
    (P.net A K).profile_seven (H.link.compare ha (mem_inter.mp hx).2 (mem_inter.mp hy).2
      (hd x (mem_inter.mp hx).1 y (mem_inter.mp hy).1))
      ((abs_le_osc _ hx hy).trans (le_of_not_gt hi))
  refine max_le (osc_le (hp.trans ht) ?_) (peak_le (hp.trans ht) fun j _ => osc_le (hp.trans ht) ?_)
  · intro x hx y hy
    exact ((le_abs_self _).trans (hc x hx y hy).1).trans ht
  · intro x hx y hy
    exact ((le_abs_self _).trans ((hc x hx y hy).2 j)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.norm (by norm_num)) hp)

theorem Valid.exceptional_weight (H : P.Valid A K b π C e) (hk : 0 < K) (he : 0 < e)
    {U : Finset I} (hu : U ⊆ A.labels) (hh : ∀ i ∈ U, P.exceptional A K i) :
    ∑ i ∈ U, A.mass i ≤ 200*K/e := by
  have hs : U ⊆ A.labels.filter (P.exceptional A K) := fun i hi => mem_filter.mpr ⟨hu hi,hh i hi⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ hi _ => A.nonnegative _ (mem_filter.mp hi).1)).trans
  exact ((P.clipped A).exceptional_mass P.raw P.hs.le P.order.scale_pos hk.le).trans
    (div_le_div_of_nonneg_left (by positivity) he H.scale)

end Lane

end KiwiLean.R412.Bump
