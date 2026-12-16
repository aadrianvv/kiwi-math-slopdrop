import KiwiLean.R412.CarrierChain

/-!
# R412: the nested-carrier and padding argument

The child's diameter controls distance to its actual representative.
In the previous metric this spends at most one half of the parent's
padding. Descendants need no independently assumed containment.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Tower

variable {X : Type*} [Fintype X] {M N : ℕ} {T : Tower X M} {D P : ℕ → PseudoMetricSpace X}
  {u : ℕ → ℝ} {h j : ℕ} {x : X} {t : Cell X M}

structure Flow (T : Tower X M) (D P : ℕ → PseudoMetricSpace X) (u : ℕ → ℝ) (N : ℕ) : Prop where
  partitions : T.valid D u N
  positive : ∀ i ≤ N, 0 < u i
  step : ∀ i < N, P (i+1) = D i
  grows : ∀ i ≤ N, ∀ a b, pdist (P i) a b ≤ pdist (D i) a b
  twice : ∀ i < N, 2 * u (i+1) ≤ u i/(8*M)

def Cushioned (T : Tower X M) (P : ℕ → PseudoMetricSpace X) (u : ℕ → ℝ)
    (h : ℕ) (t : Cell X M) (x : X) :=
  x ∈ T.cells h t ∧ ∀ w, w ∉ T.cells h t → u h ≤ pdist (P h) x w

namespace Flow

variable (f : T.Flow D P u N)
include f

theorem selected (hh : h ≤ N) (x : X) (w : X) (hw : w ∉ T.cells h (T.select h x)) :
    2*u h ≤ pdist (P h) x w := by
  apply le_of_not_gt
  intro hl
  apply hw
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  cases h with
  | zero => exact f.partitions.1 _ _ _
  | succ h =>
    rw [f.step h hh] at hl
    exact (f.partitions.2 h hh).2 x w (hl.le.trans (f.twice h hh))

theorem top (hh : h ≤ N) (x : X) :
    T.Cushioned P u h (T.select h x) x := by
  refine ⟨T.mem_select h x,fun w hw => ?_⟩
  linarith [f.positive h hh,f.selected hh x w hw]

theorem near_seed (hh : h < N) (hx : x ∈ T.cells (h+1) t) :
    pdist (D h) x (T.seed (h+1) t) < u h := by
  have he := T.seed_mem ⟨x,hx⟩
  exact (f.partitions.2 h hh).1.1 t.1 _ _ ((mem_filter.mp hx).2.trans (mem_filter.mp he).2.symm)

theorem parent (hh : h < N) (hx : x ∈ T.cells (h+1) t) :
    T.Cushioned P u h (T.select h (T.seed (h+1) t)) x := by
  let z := T.seed (h+1) t
  have he : pdist (P h) x z < u h := (f.grows h hh.le _ _).trans_lt (f.near_seed hh hx)
  have hc : ∀ w, w ∉ T.cells h (T.select h z) → u h ≤ pdist (P h) x w := by
    intro w hw
    have ht := pdist_tri (P h) z x w
    rw [pdist_sym _ z x] at ht
    linarith [f.selected hh.le z w hw]
  refine ⟨?_,hc⟩
  by_contra hn
  exact (f.positive h hh.le).not_ge ((hc x hn).trans (pdist_zero ..).le)

theorem ancestor_mem (hj : j ≤ N) (hx : x ∈ T.cells j t) (hh : h ≤ j) :
    x ∈ T.cells h (T.ancestor j t h) := by
  induction hh using Nat.decreasingInduction with
  | self => rwa [ancestor_top]
  | of_succ h hh ih =>
    rw [T.ancestor_step t hh]
    exact (f.parent (hh.trans_le hj) ih).1

theorem padded (hj : j ≤ N) (hx : T.Cushioned P u j t x) (hh : h ≤ j) :
    T.Cushioned P u h (T.ancestor j t h) x := by
  rcases hh.eq_or_lt with rfl|hl
  · rwa [ancestor_top]
  rw [T.ancestor_step t hl]
  exact f.parent (hl.trans_le hj) (f.ancestor_mem hj hx.1 hl)

theorem near_centre (hj : j ≤ N) (hx : x ∈ T.cells j t) {y : X}
    (hy : pdist (D j) x y < u j) (hh : h ≤ j) :
    pdist (D h) x (T.centres j t y h) < u h := by
  rcases hh.eq_or_lt with rfl|hl
  · rwa [centres_top]
  rw [centres,ite_eq_left hl]
  exact f.near_seed (hl.trans_le hj) (f.ancestor_mem hj hx hl)

end Flow

end KiwiLean.R412.Bump.Tower
