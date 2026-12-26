import KiwiLean.R404.Dec26OrdinaryMarginalSpectrum
import KiwiLean.R404.Dec26CCKRoomBuffer

/-! The ordinary source states only the CCK-style enclosing digital
domain, approach of its unmarked exposed edges and coordinate convergence
of its ordinary unlabelled closed-hexagon components. It never asserts
that any particular lattice domain is the distance minimizer. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead
open scoped ENNReal Topology Classical

structure EnclosingHexList {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(F:ℕ→Ω→Config)
    (a b:ℝ×ℝ)(col:Bool) where
  sites:ℕ→Set Site
  finite:∀n,(sites n).Finite
  encloses:∀ᶠ n in atTop,axialAt (mesh n) ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2)⊆sites n
  boundary:∀ε:ℝ,0<ε→∀ᶠ n in atTop,∀w∈domainDual (sites n) (mesh n),
      ∃u∈frontier (nativeAxes ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2)),dist w u<ε
  list:FullTileList μ F mesh mesh_pos sites finite col (1/8)

def EnclosingHexList.ordinary {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}{F:ℕ→Ω→Config}
    {a b c:ℝ×ℝ}{col:Bool}(D:EnclosingHexList μ F a b col)(center:aboutKernel c a b):
    OrdinaryRectangle μ F a b col where
  sites:=D.sites
  finite:=D.finite
  geometry:=buffered_from_boundary mesh_pos mesh_inf D.sites D.finite a b c center D.encloses D.boundary
  list:=D.list

theorem center_scaled_room (Q:Query)(o:ℝ×ℝ){r:ℝ}(p:0<r):
    aboutKernel o (Dlow Q o r) (Dhigh Q o r):=by
  obtain ⟨lx,hx,ly,hy⟩:=room_kernel Q.proper
  dsimp [aboutKernel,Dlow,Dhigh]
  exact ⟨by linarith only [mul_neg_of_pos_of_neg p (sub_neg.mpr lx)],
    by linarith only [mul_pos p (sub_pos.mpr hx)],
    by linarith only [mul_neg_of_pos_of_neg p (sub_neg.mpr ly)],
    by linarith only [mul_pos p (sub_pos.mpr hy)]⟩

def provider_of_enclosures {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}{F:ℕ→Ω→Config}
    (Q:Query)(source:∀a b o:ℝ×ℝ,aboutKernel o a b→EnclosingHexList μ F a b Q.colour):
    RoomProvider μ F Q:=by
  intro o r hr
  have H:=center_scaled_room Q o (by linarith only [hr] : 0<r)
  exact (source _ _ o H).ordinary H

#print axioms EnclosingHexList.ordinary
#print axioms provider_of_enclosures
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
