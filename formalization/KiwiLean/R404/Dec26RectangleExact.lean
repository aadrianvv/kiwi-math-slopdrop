import KiwiLean.R404.Dec26AnyRectangleHex
import KiwiLean.R404.Dec23PerpendicularRecords
/-! Full finite Hex alternative AND exclusion for every translated, nonsquare
axial rectangle, on any configuration. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual
open Set RimRead
open scoped Classical
noncomputable section

theorem rectangle_duality (a b l h:ℤ)(w:a<b)(v:l<h)(U:Set Site):
    (¬across (U∩latticeAxisRectangle a b l h) {z|z.1=a} {z|z.1=b}) ↔
      across (Uᶜ∩latticeAxisRectangle a b l h) {z|z.2=l} {z|z.2=h}:=by
  constructor
  · intro no
    exact (rectangle_color_choice a b l h w v U).resolve_left no
  rintro ⟨x,west,y,east,q⟩ ⟨u,north,z,south,p⟩
  obtain ⟨m,mp,mq⟩:=recordRectangleCrossingsIntersect _ _ _ _ U Uᶜ
    u z x y w v north south west east p q
  exact mq.target_mem.1 mp.target_mem.1

#print axioms rectangle_duality
end
end KiwiLean.R404.Triangular.Drive.BankDual
