import KiwiLean.R412.SearchPinEquiv
import KiwiLean.R412.SearchLegTransport

/-! The row accepted by the common uniform preprocessing, not just some
geometry depending on an optimum, is the actual forest/atlas input up to
its explicitly recoverable pin, palette, and directed-end names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 55000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X] {g : Adj X} {xs : List X}

variable (w : P.shape.PreparedRow g xs P.clues D) (o : X) (a : P.run.oriented.Rails)
  (htag : ∀ z,w.tag z=P.targetTag z)
  (hn : ∀ e,P.shape.rowSteps g P.clues D w.tag e=a.steps e)

theorem cast_site {Z : Type} {m n : ℕ} {d : ℝ} (q : Ruler Z m d) (r : Ruler Z n d)
    (hn : m=n) (hr : q=Ruler.fromIndex hn r) (j : Fin (m+1)) :
    q.site j = r.site (j.cast (congrArg (·+1) hn)) := by
  cases hn
  exact congrArg (fun t : Ruler Z m d => t.site j) hr

#print axioms cast_site

theorem raw_anchor {Y : Type} [Fintype Y] [DecidableEq Y] {h d : ℕ} {b : Shape h}
    {g : Adj Y} {xs : List Y} {c : b.Clues Y} (v : b.PreparedRow g xs c d) (o : Y)
    (j : v.Pins) : (v.scheme o).anchor j=((v.scheme o).ruler j.1).site j.2 := rfl

theorem plotted_anchor {V E Z Y C I : Type} [MetricSpace Y] {H : Diagram V E}
    {O : Host Y E} {S : Finset E} {G : SimpleGraph Z} {F : Interpolation G Y} {d : ℕ} {R : ℝ}
    {T : H.Terrain S C O F d R} [Fintype E] [Fintype Z] (A : T.Plot I) (e : E)
    (j : Fin (A.rail.steps e+1)) : A.scheme.anchor ⟨e,j⟩=(A.scheme.ruler e).site j := rfl

#print axioms raw_anchor
#print axioms plotted_anchor

theorem pin_apply (e : P.shape.Cells) (z : Fin (P.shape.rowSteps g P.clues D w.tag e+1)) :
    P.pinNames w o a hn ⟨e,z⟩ = ⟨e,z.cast (congrArg (·+1) (hn e))⟩ := rfl

#print axioms pin_apply

end KiwiLean.R412.Routing.Diagram.Search.Physical
