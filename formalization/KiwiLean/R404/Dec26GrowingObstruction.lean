import KiwiLean.R404.Dec26GrowingSignedProgramme
import KiwiLean.R404.Dec26ActualSharpPositiveProgramme
import KiwiLean.R404.Dec26ActiveShoulder
/-! Transplant the actual finite winding obstruction from a sharp small
room to a slightly larger one. Only the SMALL room needs a completed
atlas: the other direction uses soundness of the already chosen
ordinary winding certificate. No new sample or opposing continuum law. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem no_dark_through_larger_room {ρ:Type*}[Fintype ρ][Nonempty ρ]{D P Q D' P' Q':Rect}
    {cent:ρ→ Site}{x y:Site}{N d r h k k' b R:ℕ}(L:Layout D P Q cent x y N d r h k b R)
    (wide:D.inside D')(pin:P'.inside D')(qin:Q'.inside D')
    (hx:x∈core D' P' k')(hy:y∈core D' Q' k')
    (clear:∀j,let V:=Rect.box (cent j) (2*d);
      clearRoom V D P Q (midWidth k r h)→ clearRoom V D' P' Q' (midWidth k' r h))
    (outside:∀j (i:Port ρ N),let V:=Rect.box (cent j) (2*d);
      outsideBit V D cent d r i→ outsideBit V D' cent d r i)
    (side:∀j s,let V:=Rect.box (cent j) (2*d);openSide V D s→ openSide V D' s)
    {ω:Config}(clean:ω∉SingleMove.charge D P Q R)
    (regular:∀i:Port ρ N,¬regularObstruction ω (vertexCenter cent d r i) r h)
    (corners:CornerClear (openSites ω) (fun v=>boxAround (panelCorners D cent d v) (r+(h+2)))
      (fun v=>boxAround (panelCorners D cent d v) b))
    (promote:∀v:Atom ρ N,canRead D cent d r h v→ activeShoulder D cent d v→ observed D cent d r ω v→ observed D' cent d r ω v)
    (no:¬SingleMove.linkRead D P Q false ω):¬SingleMove.linkRead D' P' Q' false ω:=by
  have old:=(actual_sharp_compiled L clean regular corners).mp no
  have trim:=(masked_program D P Q cent d r h (midWidth k r h) x y _).mp old
  have live:=(mask_inactive_wall D P Q cent d r h (midWidth k r h) x y _).mp trim
  have program:=read_program_enlarges D P Q D' P' Q' cent d r h _ _ x y (Rect.inside_sub wide)
    clear outside side (fun v c=>promote v c.2.1 c.1 c.2.2) live
  obtain ⟨lx,hx',ly,hy'⟩:=wide
  obtain ⟨dX,dY⟩:=L.span
  obtain ⟨_,rh,_,dg⟩:=L.mesh
  have small (i:ρ):(Rect.box (cent i) (2*d)).smallFor D':=by
    obtain ⟨a,b⟩:=layout_small L i
    exact ⟨a.trans (by omega),b.trans (by omega)⟩
  have vote:=(compiled_program D' P' Q' cent N d r h _ x y ω small).mpr program
  have deny:=physical_atlas_sound D' P' Q' cent N d r h k' ω x y hx hy rh dg
    (by omega) (by omega) (fun j=>(L.rooms j).1) (fun j=>(L.rooms j).2)
    (fun i=>(L.gates i).1) (fun i=>(L.gates i).2) (fun i _=>regular i) vote
  exact fun link=>deny (original_le_wired (fun z hz=>⟨P'.self_grow k' hz,Rect.inside_sub pin hz⟩)
    (fun z hz=>⟨Q'.self_grow k' hz,Rect.inside_sub qin hz⟩) link)

#print axioms no_dark_through_larger_room
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
