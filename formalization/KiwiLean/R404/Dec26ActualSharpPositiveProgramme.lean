import KiwiLean.R404.Dec26TrueReadPrices
import KiwiLean.R404.Dec26CompiledPositiveAtlas
/-! Final finite-scale statement in terms of actual same-sample positive
segment-to-segment reads. No event about a loop, artificial curvature,
or marked phase remains in the output observation family. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory GPSPlane.Cutoff.Moment.Seam
open scoped Classical BigOperators
noncomputable section

theorem layout_small {ρ:Type*}{D P Q:Rect}{cent:ρ→Site}{x y:Site}{N d r h k b R:ℕ}
    (L:Layout D P Q cent x y N d r h k b R)(i:ρ):(Rect.box (cent i) (2*d)).smallFor D:=by
  obtain ⟨lx,ly⟩:=L.span
  change _-_≤D.xhi-D.xlo ∧ _-_≤D.yhi-D.ylo
  dsimp only [Rect.box]
  omega

theorem actual_sharp_compiled {ρ:Type*}[Fintype ρ][Nonempty ρ]
    {D P Q:Rect}{cent:ρ→Site}{x y:Site}{N d r h k b R:ℕ}(L:Layout D P Q cent x y N d r h k b R)
    {ω:Config}(clean:ω∉SingleMove.charge D P Q R)
    (regular:∀i:Port ρ N,¬regularObstruction ω (vertexCenter cent d r i) r h)
    (corners:CornerClear (openSites ω) (fun v=>boxAround (panelCorners D cent d v) (r+(h+2)))
      (fun v=>boxAround (panelCorners D cent d v) b)):
    (¬SingleMove.linkRead D P Q false ω) ↔
      readProgram (N:=N) D P Q cent d r h (midWidth k r h) x y (observed D cent d r ω):=
  (actual_sharp_read L clean regular corners).trans
    (compiled_program D P Q cent N d r h (midWidth k r h) x y ω (layout_small L))

theorem actual_sharp_compiled_price {ρ:Type*}[Fintype ρ][Nonempty ρ]
    {D P Q:Rect}{cent:ρ→Site}{x y:Site}{N d r h k b R:ℕ}(L:Layout D P Q cent x y N d r h k b R)
    (μ:Measure Config)[IsFiniteMeasure μ]{A B:ℝ}
    (four:∀i:Port ρ N, μ.real (gateLoss (vertexCenter cent d r i) r h)≤A)
    (one:∀v:ρ×CornerIndex, μ.real (cornerLoss (panelCorners D cent d v) (r+(h+2)) b)≤B):
    μ.real {ω|¬((¬SingleMove.linkRead D P Q false ω) ↔
      readProgram (N:=N) D P Q cent d r h (midWidth k r h) x y (observed D cent d r ω))} ≤
      μ.real (SingleMove.charge D P Q R) + ((Fintype.card ρ^2*(4*N):ℕ):ℝ)*A +
      ((Fintype.card ρ*8:ℕ):ℝ)*B:=by
  have eq (ω:Config):=compiled_program D P Q cent N d r h (midWidth k r h) x y ω (layout_small L)
  simpa only [eq] using actual_sharp_error L μ four one

#print axioms actual_sharp_compiled
#print axioms actual_sharp_compiled_price
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
