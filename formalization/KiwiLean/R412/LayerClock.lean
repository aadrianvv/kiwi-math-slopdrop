import KiwiLean.R412.ChartLayer
import KiwiLean.R412.ClockMass
import KiwiLean.R412.ClockSearch

/-!
# R412: the feasible arrays supply a genuine clock and volume data

Choose the minimizing quotient for each scale and use the exact
finite suppression mask. The LP rows, rather than a preassembled
clock or a separation premise, supply both Input and Volume. The
directional data consist of the two nets from the same raw chain
and the actual chart cost records.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Adaptive Threshold Parameters

variable {X I B L E : Type*} [Fintype X] [Fintype L] [DecidableEq L] {M N m : ℕ}

structure Frame (X I B L E : Type*) [Fintype X] (M N m : ℕ) where
  graph : SimpleGraph X
  atlas : Atlas X B L
  aux : X → Prop
  support : E → Finset X
  steps : E → ℕ
  unit : ℝ
  labels : Family I X
  z : I → X
  d : Coordinates X m
  vertices : List X
  K : ℝ
  b : ℝ
  scale : ℕ → ℝ
  allVertices : ∀ a, a ∈ vertices
  anchors : ∀ i ∈ labels.labels, z i ∈ labels.points i
  weights : ∀ x, (∑ i ∈ labels.labels with z i = x, labels.mass i) ≤ K
  start : (Fintype.card X:ℝ) ≤ scale 0
  stop : scale N = 1
  count : N+1 ≤ M
  size : b ≤ M
  radix_eq : ∀ j < N, scale j = radix M * scale (j+1)

namespace Frame

variable (R : Frame X I B L E M N m)

abbrev layer (y : Point m) (j : ℕ) :=
  ChartLayer R.atlas R.steps R.unit R.b R.K R.aux R.support R.labels (R.scale j) M
    (R.d.σ (fun i => (y i:ℝ)) j)

structure Feasible (y : Point m) : Prop where
  base : R.d.BaseRows (fun i => (y i:ℝ)) R.graph R.labels R.z N R.scale R.K
  layers : ∀ j ≤ N, Nonempty (R.layer y j)

variable {R} {y : Point m}

theorem Feasible.assemble (H : R.Feasible y) (V : ∀ j, j ≤ N → R.layer y j) :
    ∃ C : Clock X I M N m,
      C.coor = R.d ∧ C.vertices = R.vertices ∧ C.values = y ∧
      C.labels = R.labels ∧ C.K = R.K ∧ C.b = R.b ∧ C.s = R.scale ∧
      C.Input ∧ C.Volume R.z ∧
      ∀ j (hj : j ≤ N), (V j hj).Controls (C.profile j) ∧
        C.blocked j = (V j hj).table.mask (lam M R.b) := by
  choose π hπ using fun j hj => (V j hj).controls (H.base.metric j hj)
  let C : Clock X I M N m :=
    ⟨y,R.d,R.vertices,H.base.path_data R.allVertices,R.labels,R.K,R.b,R.scale,
      fun j => if hj : j ≤ N then π j hj else π 0 (Nat.zero_le _),
      fun j => if hj : j ≤ N then (V j hj).table.mask (lam M R.b) else ∅⟩
  have he (j : ℕ) (hj : j ≤ N) : (V j hj).Controls (C.profile j) ∧
      C.blocked j = (V j hj).table.mask (lam M R.b) := by
    simp only [C,dite_eq_left hj]
    exact ⟨hπ j hj,trivial⟩
  refine ⟨C,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,he⟩
  · have V0 := V 0 (Nat.zero_le _)
    refine ⟨lt_of_lt_of_le (Nat.succ_pos _) R.count,R.count,V0.hb,R.size,V0.hk,
      fun j hj => (V j hj).hs,R.radix_eq,H.base.pay,H.base.extra_pay,?_⟩
    intro j hj x hx u hu
    rw [(he j hj).2] at hx
    exact (he j hj).1.separates x (mem_filter.mp hx).2 u hu
  · exact ⟨R.anchors,R.start,R.stop,R.weights,H.base.cap,H.base.volume⟩

theorem supplies {P : Point m → Prop} (R : Frame X I B L E M N m)
    (h : ∀ y, P y → R.Feasible y) : Clock.Supplies I M N P R.d R.vertices := by
  intro y hy
  have H := h y hy
  obtain ⟨C,hd,hv,he,_,_,_,_,hc,_⟩ := H.assemble (fun j hj => (H.layers j hj).some)
  exact ⟨C,hd,hv,he,hc⟩

end Frame
end KiwiLean.R412.Bump
