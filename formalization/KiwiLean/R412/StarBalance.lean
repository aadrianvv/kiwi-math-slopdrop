import KiwiLean.R412.StarPotential
import KiwiLean.R412.AxisTransport

/-!
# R412: the one-star balance implies every local LP coupling

The one-star identity is an unoriented statement about a multiset
of projected positions. In a hop, remove each endpoint copy of the
joining link and insert the direct comparison instead. The gate
terms cancel. No chart ordering or two-star flow premise remains.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan
open Adaptive

variable {X B L E Y : Type*} [Fintype L] [DecidableEq L] [MetricSpace Y]
  {D : ℝ} {A : Atlas X B L} {T : Host Y E} {C : E → ProjectionAxis X D}
  {F : X → Y} (P : StarPlan A E)

structure Centered (T : Host Y E) (C : E → ProjectionAxis X D) (F : X → Y) : Prop where
  gate : ∀ l, P.place T C (P.long l) (A.gate l) = F (A.gate l)
  difference : ∀ c x y, A.tag x = c → A.tag y = c → ∀ φ : Y → ℝ,
    P.potential T C φ c y - P.potential T C φ c x = φ (F y)-φ (F x)

variable {P}

theorem Centered.hop (h : P.Centered T C F) (e : L) (x y : X)
    (hx : A.graph.src e = A.tag x) (hy : A.graph.dst e = A.tag y) (φ : Y → ℝ) :
    (P.hop e x y).flow T C φ = φ (F y)-φ (F x) := by
  have hh : A.tag (A.head e) = A.graph.src (A.rev e) := A.gate_tag _
  have he : P.place T C (P.long (A.rev e)) (A.head e) = F (A.head e) := h.gate _
  rw [StarPlan.hop,ChartWord.flow_append,ChartWord.flow_append,P.flow_side,P.flow_side,
    P.flow_leg,h.difference _ _ _ hx.symm (A.gate_tag _) φ,
    h.difference _ _ _ hh (hy.symm.trans (A.src_rev e).symm) φ,h.gate,he,P.reverse]
  ring

theorem Centered.balance (h : P.Centered T C F) (x y : X) (o : Option L)
    (hp : A.path x y (localRoute o)) :
    (P.parts x y (localRoute o)).Balances T C (F x) (F y) := by
  rw [parts,ChartWord.balances_iff]
  intro φ
  cases o with
  | none =>
    rw [localRoute,word,staying,P.flow_block]
    exact h.difference _ _ _ rfl (Eq.symm hp) φ
  | some e => exact h.hop e x y hp.1 hp.2 φ

theorem Centered.carries (h : P.Centered T C F) (x y : X) (o : Option L)
    (hp : A.path x y (localRoute o)) :
    (P.parts x y (localRoute o)).Carries T C (F x) (F y) :=
  (h.balance x y o hp).carries

variable {I : Type*} {N : ℕ} {S : Sheet X I B L E N} (V : StarPlan S.atlas E)
  {G : Interpolation S.graph Y} {axis : E → ProjectionAxis X S.D}

def transport (he : S.parts = V.parts) (h : V.Centered T axis G.send)
    (sites : ∀ e, (axis e).Sites (S.steps e))
    (hag : ∀ e, S.ruler e =
      (sites e).ruler (S.ruler e).paired (S.ruler e).tied (S.ruler e).norm_ge)
    (hj : ∀ e x y, (S.ruler e).paired.Adj x y → |(axis e).t x - (axis e).t y| ≤ 1)
    (hz : ∀ e x y, (S.ruler e).tied x y → (axis e).t x = (axis e).t y)
    (hw : ∀ e, G.Projects S.labels (S.support e) (axis e).t (T.atPos e)) :
    S.Transport G T :=
  ⟨axis,sites,hag,hj,hz,hw,fun x y o hp => by rw [he]; exact h.carries x y o hp⟩

end KiwiLean.R412.StarPlan
