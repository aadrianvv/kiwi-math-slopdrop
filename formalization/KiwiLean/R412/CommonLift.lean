import KiwiLean.R412.LaneDensity

/-!
# R412: the exact comparisons on a lifted label ball

There is one simultaneous set of varying edge copies. The normalized
directional sums are evaluated on those copies *before* taking the
maximum over levels. At a first crossing one of the two nets of one
copy has the required spread. No density or no-wrap statement is
assumed about the resulting quotient.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Threshold

structure Charts (X E : Type*) where
  lane : ℕ → E → Bool → Lane X
  radial : E → X → ℝ
  norm : ℝ
  span : ℝ
  epsilon : ℝ
  hn : 1 ≤ norm
  hd : 0 ≤ span
  he : 0 < epsilon

namespace Charts

variable {X I E : Type*} {M N m : ℕ} (Q : Charts X E) (C : Clock X I M N m)

@[instance_reducible] def eta (j : ℕ) (u : E) :=
  ((Q.lane j u false).net C.labels C.K).direction ((Q.lane j u true).net C.labels C.K)

def cost (G : Finset E) (x y : X) (j : ℕ) :=
  (∑ u ∈ G, pdist (Q.eta C j u) x y)/C.b

def radial_cost (G : Finset E) (x y : X) :=
  (∑ u ∈ G, |Q.radial u x - Q.radial u y|)/C.b

def loss (b : ℝ) := 2*Q.norm*b + Q.span

def wraps (i : I) := ∃ j ≤ N, ∃ u a, (Q.lane j u a).exceptional C.labels C.K i

structure Valid : Prop where
  lanes : ∀ j ≤ N, ∀ u a, (Q.lane j u a).Valid C.labels C.K C.b (C.profile j) Q.norm Q.epsilon

/-- A common ball lift supplies a route upper bound for each level
and the coherent cost on this very same route. This is the geometric
interface; the conclusions about label sizes and densities are proved
below from these pointwise bounds. -/
structure Lift (G : Finset E) (x y : X) : Prop where
  count : (G.card : ℝ) ≤ C.b
  support : ∀ j ≤ N, ∀ u ∈ G, ∀ a, x ∈ (Q.lane j u a).support ∧ y ∈ (Q.lane j u a).support
  radial : ∀ u ∈ G, |Q.radial u x - Q.radial u y| ≤ Q.span
  level : ∀ j ≤ N, pdist (C.profile j) x y ≤ Q.cost C G x y j

theorem clipped_mem {A : Family I X} {i : I} {x : X} {P : Lane X}
    (hx : x ∈ A.points i) (hp : x ∈ P.support) : x ∈ (P.clipped A).points i :=
  mem_inter.mpr ⟨hx,hp⟩

variable [Fintype X] [DecidableEq X]

structure Coherent (W : History X M) (D : PseudoMetricSpace X) : Prop where
  dominates : ∀ x y, pdist (C.delta W N) x y ≤ pdist D x y
  shared : ∀ i ∈ C.labels.labels, ∀ x ∈ C.labels.points i, ∀ y ∈ C.labels.points i,
    ∃ G, Q.Lift C G x y ∧
      pdist D x y ≤ max (pdist (C.delta W N) x y)
        (max (peak (range (N+1)) (Q.cost C G x y)) (Q.radial_cost C G x y))

variable {Q C} {D : PseudoMetricSpace X} {W : History X M} {i : I} {j : ℕ} {r : ℝ}

theorem Coherent.witness (L : Q.Coherent C W D) (H : C.Input)
    (hi : i ∈ C.labels.labels) (hj : j ≤ N) (hr : 0 < r) (hp : C.profile_hit j r i) :
    ∃ u a, r ≤ (Q.lane j u a).spread C.labels C.K i := by
  obtain ⟨x,hx,y,hy,hd⟩ := hp
  obtain ⟨G,hG,_⟩ := L.shared i hi x hx y hy
  have hb := zero_lt_one.trans_le H.hb
  have he := (le_div_iff₀ hb).mp (hd.trans (hG.level j hj))
  obtain ⟨u,hu,hu'⟩ := Threshold.LiftEdge.large_term (mul_pos hr hb) hb G hG.count _ he
  rw [mul_div_cancel_right₀ _ hb.ne'] at hu'
  change r ≤ max (((Q.lane j u false).net C.labels C.K).peak x y)
    (((Q.lane j u true).net C.labels C.K).peak x y) at hu'
  have hl (a : Bool) : ((Q.lane j u a).net C.labels C.K).peak x y ≤
      (Q.lane j u a).spread C.labels C.K i :=
    Lane.peak_le_spread (P := Q.lane j u a) (A := C.labels) (i := i)
      (clipped_mem hx (hG.support j hj u hu a).1)
      (clipped_mem hy (hG.support j hj u hu a).2) C.K
  exact ⟨u,(le_max_iff.mp hu').elim (fun h => ⟨false,h.trans (hl false)⟩)
    (fun h => ⟨true,h.trans (hl true)⟩)⟩

end Charts

end KiwiLean.R412.Bump
