import KiwiLean.R404.Dec23ExteriorRelativeFrame
import KiwiLean.R404.TriangularEuclideanMultipointCutoff
/-! Genuine unrestricted-plane common connectivity, not a conditional
exclusion of a distant exterior. Point and disk events agree on actual
local open rims; different disk links need not share endpoints without
the rims. No restriction on the existence of an infinite component. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set MeasureTheory
open scoped Classical

def pointLinks {ι:Type*}(x:ι→Site)(o:ι):Set Config:={w|∀i,Walk (openSites w) (x o) (x i)}
def radialLinks {ι:Type*}(R δ:ℝ)(z:ι→PhysicalPlane)(o:ι):Set Config:=
  diskLinks (fun _=>locatedDisk R (z o) δ) (fun i=>locatedDisk R (z i) δ)

theorem no_link_empty (w:Config)(D:Set Site):¬OpenBetween w D ∅:=fun ⟨_,_,_,no,_⟩=>no

theorem point_links_iff_empty_cut {ι:Type*}(w:Config)(x:ι→Site)(o:ι):
    w∈pointLinks x o ↔ PointCutoff w x o ∅:=and_iff_left (no_link_empty w {x o}) |>.symm

theorem links_iff_empty_proxy {ι:Type*}(w:Config)(R δ:ℝ)(z:ι→PhysicalPlane)(o:ι):
    w∈radialLinks R δ z o ↔ DiskCutoffProxy w (fun i=>locatedDisk R (z i) δ) o ∅:=
  (and_iff_left (no_link_empty w _)).symm

theorem point_is_links_on_rims {ι:Type*} (G:MultipointCircuits ι){w:Config}
    (opened:G.RimsOpen w){R δ b b':ℝ} (z:ι→PhysicalPlane)(o:ι)
    (centers:∀i,G.center i∈locatedDisk R (z i) δ)
    (small:∀i,locatedDisk R (z i) δ⊆G.inside i)
    (zones:∀i,G.zone i⊆locatedDisk R (z i) b')(gap:b'<b)
    (arms:∀i,OpenBetween w {G.center i} (locatedExterior R (z i) b)):
    w∈pointLinks G.center o ↔ w∈radialLinks R δ z o:=by
  have hit (i:ι):OpenBetween w {G.center i} (G.zone i)ᶜ:=by
    obtain ⟨a,atA,y,yb,walk⟩:=arms i
    refine ⟨a,atA,y,?_,walk⟩
    intro inZ
    have d:dist (scaledEquilateral R y) (z i)≤b':=zones i inZ
    have e:b≤dist (scaledEquilateral R y) (z i):=yb
    linarith
  exact (point_links_iff_empty_cut ..).trans ((G.pointCutoff_iff_diskCutoffProxy opened centers small hit o (by simp)).trans (links_iff_empty_proxy ..).symm)

theorem congr_links_on_common_rims {ι:Type*}(G:MultipointCircuits ι){w v:Config}
    (one:G.RimsOpen w)(two:G.RimsOpen v)(agree:Set.EqOn w v G.visible)
    {R δ:ℝ}(z:ι→PhysicalPlane)(o:ι)(zones:∀i,G.zone i⊆locatedDisk R (z i) δ)
    (sep:Pairwise fun i j=>δ+δ<dist (z i) (z j)):
    w∈radialLinks R δ z o ↔ v∈radialLinks R δ z o:=by
  exact (links_iff_empty_proxy ..).trans ((G.diskCutoffProxy_congr_of_common_rims one two agree zones
    (fun _ _ h=>locatedDisk_disjoint (sep h)) o (fun _=>by simp)).trans (links_iff_empty_proxy ..).symm)

#print axioms point_is_links_on_rims
#print axioms congr_links_on_common_rims
end KiwiLean.R404.Triangular.PlaneFusion
