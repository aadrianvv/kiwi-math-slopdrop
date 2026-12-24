import KiwiLean.R398.KSHexOffset

/-!
# Separating a chart probe from a pair of boundary marks

At most one of three well-separated marks can be close to the
target. Any remaining pair is sufficient for the two-mark offset;
the near route stays on the other side of a fixed buffer.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

variable {V S : Set Site} {p q : Site} {m n : Mid}
variable {D : Pointed V} {t h : ℝ}

theorem distant_marks {z : Triple} (w : SC.Wide z) (t : ℝ) :
    ∃ i : Fin 3, 1/8 ≤ dist (direction (![0,z 0,z 1] i)) (direction t) ∧
      1/8 ≤ dist (direction (![0,z 0,z 1] (i+1))) (direction t) := by
  let d (s : ℝ) := dist (direction s) (direction t)
  have pair {x y : ℝ} (l : x+1/2 ≤ y) (r : y+1/2 ≤ x+2*π) : 1/4 ≤ d x+d y := by
    have h := dist_triangle (direction x) (direction t) (direction y)
    rw [dist_comm (direction t)] at h
    exact (SC.chord_gap l r).trans h
  have ab : 1/4 ≤ d 0+d (z 0) := pair (by linarith only [w.start])
    (by linarith only [w.next,w.last,w.endpt])
  have ac : 1/4 ≤ d 0+d (z 1) := pair (by linarith only [w.start,w.next])
    (by linarith only [w.last,w.endpt])
  have bc : 1/4 ≤ d (z 0)+d (z 1) := pair w.next
    (by linarith only [w.start,w.last,w.endpt])
  by_cases a : 1/8 ≤ d 0
  · by_cases b : 1/8 ≤ d (z 0)
    · exact ⟨0,a,b⟩
    exact ⟨2,(show 1/8 ≤ d (z 1) by linarith only [bc,b]),a⟩
  exact ⟨1,(show 1/8 ≤ d (z 0) by linarith only [ab,a]),
    (show 1/8 ≤ d (z 1) by linarith only [ac,a])⟩

theorem chart_roads {j k : Mid} (D : Pointed V)
    (hj : Active V j) (hk : Active V k) (hm : Active V m) (hn : Active V n)
    {a b : ℝ} (first : point j = D.edge a) (second : point k = D.edge b)
    (fa : 1/8 ≤ dist (direction a) (direction t)) (fb : 1/8 ≤ dist (direction b) (direction t))
    (small : localError tileConstant holder V ≤ 1/1000)
    (fine : localError tileConstant holder V ≤ h) (tiny : h ≤ 1/100)
    (left : dist (D.relative (point m)) (direction t) ≤ h) (right : point n = D.edge t) :
    ∃ P : Probe (graph V) (middleVertex hm) (middleVertex hn),
      Roads P.sites (middleVertex hj) (middleVertex hk)
        (fun x => SC.chartCoord D t x ≤ 4*h) (fun x => 1/100 ≤ SC.chartCoord D t x) := by
  obtain ⟨P,pr⟩ := chart_probe hm hn D fine left right
  obtain ⟨Q,qr⟩ := remote_probe D hj hk first second fa fb small
  refine ⟨P,roads_of_probes Q (U := {x | SC.chartCoord D t x ≤ 1/20}) pr
    (fun v hv x hx touch => (qr v hv x hx touch).not_ge)
    (fun _ le => le.trans (by linarith only [tiny])) ?_⟩
  intro x hx close y hy e
  change SC.chartCoord D t y ≤ 1/20
  rcases e with rfl|e
  · linarith only [close]
  have cmp := SC.chartCoord_mesh D t x hx y hy e
  linarith only [close,(abs_le.mp cmp).2,small]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
