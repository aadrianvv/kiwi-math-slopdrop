import KiwiLean.R404.Dec25CorridorWiredPaint
import KiwiLean.R404.TriangularArmTranslation

/-! A shifted measurement is still a measurement of the same single
physical configuration. The banks and its punctured annulus translate
together, so the exact exterior oracle never introduces independent
color or wire samples at the different marked positions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set RimRead
open scoped Classical

def placedBank (c:Site)(P:Set Site):Set Site:=(fun z=>c+z) '' P

theorem across_placed (c:Site)(W P Q:Set Site):
    across ((fun z=>c+z) ⁻¹' W) P Q ↔ across W (placedBank c P) (placedBank c Q):=by
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    exact ⟨c+x,⟨x,hx,rfl⟩,c+y,⟨y,hy,rfl⟩,path.add_left c (fun _ hz=>hz)⟩
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,path⟩
  have inv:=path.add_left (-c) (V:=(fun z=>c+z) ⁻¹' W) (by
    intro z hz
    change c+(-c+z)∈W
    simpa only [add_neg_cancel_left] using hz)
  exact ⟨x,hx,y,hy,by simpa only [neg_add_cancel_left] using inv⟩

theorem origin_mask_eq_placed (c:Site)(u:Config)(b:Bool)(s t:ℕ):
    {z| z∈boxAround 0 t ∧ z≠0 ∧ shiftConfig c u z=b} \ boxAround 0 s =
    (fun z=>c+z) ⁻¹' {w|w∈boxAround c t \ boxAround c s ∧ u w=b}:=by
  ext z
  have dist:latticeDist c (c+z)=latticeDist 0 z:=by
    simpa only [add_zero] using latticeDist_add_left c 0 z
  have zero:(0:Site)∈boxAround 0 s:=by
    change latticeDist 0 0≤s
    simp [latticeDist,siteRadius]
  change ((latticeDist 0 z≤t ∧ z≠0 ∧ u (c+z)=b) ∧ ¬latticeDist 0 z≤s) ↔
    ((latticeDist c (c+z)≤t ∧ ¬latticeDist c (c+z)≤s) ∧ u (c+z)=b)
  rw [dist]
  constructor
  · rintro ⟨⟨l,_,e⟩,h⟩;exact ⟨⟨l,h⟩,e⟩
  rintro ⟨⟨l,h⟩,e⟩
  exact ⟨⟨l,fun eq=>h (eq.symm ▸ zero),e⟩,h⟩

theorem placed_paint_oracle {A:Finset Site}{r t s:ℕ}{c:Site}(mem:c∈A)(rs:r≤s)
    (sep:∀i j:A,i≠j → (r+s)<latticeDist i.val j.val)
    (u:Config)(P Q:Set Site)(σ:A→Bool)(b:Bool):
    let D:=boxAround c t \ boxAround c s
    across ({z| z∈boxAround 0 t ∧ z≠0 ∧ shiftConfig c (fixedCoat A r σ u) z=b} \ boxAround 0 s) P Q ↔
    paintedOracle (clippedPieces A r D) (paintExteriorColor A r u b D)
      (placedBank c P) (placedBank c Q) σ b:=by
  intro D
  rw [origin_mask_eq_placed,across_placed]
  exact annular_paint_oracle mem rs sep u _ _ σ b

#print axioms placed_paint_oracle
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
end
