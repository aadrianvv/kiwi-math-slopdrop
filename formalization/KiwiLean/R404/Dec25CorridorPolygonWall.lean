import KiwiLean.R404.Dec25CorridorVirtualWall
import KiwiLean.R404.TriangularGridOrient

/-! A polygonal port can have horizontal or vertical faces, and two
different incident rooms at a reentrant vertex. Every single contact
uses its own face orientation on the *same* original coloring; all
ends at the finitely many corners may instead be charged to one arm.
Only the side of the wall from which the arm approaches must lie in D. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set
open scoped Classical

structure PatchFace where
  swap : Bool
  turn : Bool
  c : Site
deriving DecidableEq

def PatchFace.o (f:PatchFace) := orientSite f.swap f.turn
def PatchFace.pull (f:PatchFace)(Z:Set Site):Set Site:=f.o ⁻¹' Z

private theorem face_walk (f:PatchFace){D:Set Site}{u:Config}{a b:Site}
    (w:Walk (D∩openSites u) a b):
    Walk (f.pull D ∩ openSites (orientConfig f.swap f.turn u)) (f.o a) (f.o b):=by
  apply w.orient_of_mapsTo f.swap f.turn
  intro z h
  change orientSite _ _ (orientSite _ _ z)∈D ∧ u (orientSite _ _ (orientSite _ _ z))=true
  rw [orientSite_involutive f.swap f.turn z]
  exact ⟨h.1,h.2⟩

private theorem face_back (f:PatchFace){D P B:Set Site}{u:Config}
    (h:across (f.pull D∩openSites (orientConfig f.swap f.turn u)) (f.pull P) (f.pull B)):
    across (D∩openSites u) P B:=by
  obtain ⟨x,px,y,by',w⟩:=h
  exact ⟨f.o x,px,f.o y,by',w.orient_of_mapsTo f.swap f.turn (fun _ z=>z)⟩

/-- All terminal pairs attached to a panel may reuse these very same
face/vertex error events. The large start-bank P need not be connected. -/
theorem polygon_bank_read {D P B A:Set Site}{u:Config}{F:Finset PatchFace}{C:Finset Site}
    {r t v H:ℕ}(rt:r≤t)(inside:B⊆A)
    (cover:∀x∈A,x∈D→x∈B ∨ (∃c∈C,x∈boxAround c v) ∨
      ∃f∈F,f.o x∈boxAround f.c r ∧ f.o x∈upperHalf f.c)
    (valid:∀f∈F,∀z∈boxAround f.c (t+2),z∈upperHalf f.c → f.o z∈D)
    (bank:∀f∈F,∀z∈boxAround f.c (t+2),z.2=f.c.2 → f.o z∈B)
    (far:∀f∈F,∀a∈P,f.o a∉boxAround f.c (t+2))
    (farv:∀c∈C,Disjoint P (boxAround c H))
    (clean:∀f∈F,¬wallMiss f.c r (t+1) (orientConfig f.swap f.turn u))
    (corner:∀c∈C,¬across (openSites u) (boxAround c v) (boxAround c H)ᶜ):
    across (D∩openSites u) P A ↔ across (D∩openSites u) P B :=by
  constructor
  · rintro ⟨a,pa,x,ax,w⟩
    by_contra miss
    rcases cover _ ax w.target_mem.1 with old|⟨c,ci,near⟩|⟨f,fi,near,up⟩
    · exact miss ⟨a,pa,x,old,w⟩
    · exact corner c ci ⟨x,near,a,fun h=>disjoint_left.mp (farv c ci) pa h,w.symm.mono inter_subset_right⟩
    apply clean f fi
    apply virtual_bank_miss near up rt (far f fi a pa) (D:=f.pull D) (B:=f.pull B)
      (P:=f.pull P) (show f.o a∈f.pull P by
        change orientSite _ _ (orientSite _ _ a)∈P
        simpa only [orientSite_involutive f.swap f.turn a] using pa)
      (face_walk f w) (valid f fi) (bank f fi)
    exact fun h=>miss (face_back f h)
  · rintro ⟨a,pa,b,bb,w⟩
    exact ⟨a,pa,b,inside bb,w⟩

#print axioms polygon_bank_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

