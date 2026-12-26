import KiwiLean.R404.Dec26EligibleSegmentAtoms
import KiwiLean.R404.Dec26ProgramCoefficients
/-! Genuine ordinary rectangular inputs: a source chart can be empty
but cannot have collapsed to a single line by merely touching the raw
board. All bit banks can be clipped to the actual room on the same
field, without changing their truth value. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

private theorem clear_ne {a b:ℤ}{H:ℕ}(c:clearLine a b H):a≠b:=by
  rcases c with h|h <;> omega
private theorem proper_interval {a b l u:ℤ}(pos:a<b)(prop:l<u)(n1:a≠u)(n2:b≠l)
    (shared:max a l≤min b u):max a l<min b u:=by omega

theorem transverse_room {D:Rect}{c:Site}{d H:ℕ}(pd:0<d)(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (tr:Transverse D c d H)(u:(meetRects (Rect.box c (2*d)) D).sites.Nonempty):
    let V:=meetRects (Rect.box c (2*d)) D
    V.xlo<V.xhi ∧ V.ylo<V.yhi:=by
  obtain ⟨z,zx,wx,zy,wy⟩:=u
  have pos:(0:ℤ)<d:=by exact_mod_cast pd
  have xl:=clear_ne (tr.1 true).2
  have xh:=clear_ne (tr.1 false).1
  have yl:=clear_ne (tr.2 true).2
  have yh:=clear_ne (tr.2 false).1
  dsimp only [rail] at xl xh yl yh
  change max (c.1-↑(2*d:ℕ)) D.xlo<min (c.1+↑(2*d:ℕ)) D.xhi ∧
    max (c.2-↑(2*d:ℕ)) D.ylo<min (c.2+↑(2*d:ℕ)) D.yhi
  have bx:=zx.trans wx
  have byy:=zy.trans wy
  change max (c.1-↑(2*d:ℕ)) D.xlo≤min (c.1+↑(2*d:ℕ)) D.xhi at bx
  change max (c.2-↑(2*d:ℕ)) D.ylo≤min (c.2+↑(2*d:ℕ)) D.yhi at byy
  push_cast at bx byy ⊢
  exact ⟨proper_interval (by omega) dx xl xh bx,proper_interval (by omega) dy yl yh byy⟩

theorem clip_link (V A B:Rect)(b:Bool)(ω:Config):
    SingleMove.linkRead V A B b ω ↔ SingleMove.linkRead V (meetRects A V) (meetRects B V) b ω:=by
  unfold SingleMove.linkRead
  rw [meetRects_sites,meetRects_sites]
  constructor
  · rintro ⟨x,xa,y,yb,w⟩
    exact ⟨x,⟨xa,w.1.1⟩,y,⟨yb,w.target_mem.1⟩,w⟩
  rintro ⟨x,xa,y,yb,w⟩
  exact ⟨x,xa.1,y,yb.1,w⟩

theorem clipped_inside (P V:Rect):(meetRects P V).inside V:=
  ⟨le_max_right ..,min_le_right ..,le_max_right ..,min_le_right ..⟩

theorem clipped_eligible_banks {ρ:Type*}{N:ℕ}(D:Rect)(c:ρ→Site)(d r h:ℕ)(v:Atom ρ N)
    (pd:0<d)(gap:r<h+2)(ok:canRead D c d r h v):
    let V:=atomBoard D c d v
    let a:=meetRects (atomPorts D c d r v).1 V
    let b:=meetRects (atomPorts D c d r v).2 V
    a.inside V ∧ b.inside V ∧ lineLike a ∧ lineLike b ∧ Disjoint a.sites b.sites:=by
  dsimp only
  obtain ⟨la,lb⟩:=source_atoms_flat D c d r v
  refine ⟨clipped_inside ..,clipped_inside ..,line_meet _ _ la,line_meet _ _ lb,?_⟩
  rw [meetRects_sites,meetRects_sites]
  exact (eligible_atoms_disjoint D c pd gap v ok).mono inter_subset_left inter_subset_left

#print axioms transverse_room
#print axioms clip_link
#print axioms clipped_eligible_banks
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
