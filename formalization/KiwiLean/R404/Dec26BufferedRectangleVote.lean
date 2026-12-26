import KiwiLean.R404.Dec26OrdinarySlopeGeometry

/-! A buffered lattice experiment records the actual board and its two
actual banks separately. A common shift of this one experiment preserves
its probability, but different shifts in a panel are never identified. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead
open scoped Topology Classical

def Dlow (Q:Query)(o:ℝ×ℝ)(r:ℝ):ℝ×ℝ:=o+r•(lo Q.domain-mid Q.domain)
def Dhigh (Q:Query)(o:ℝ×ℝ)(r:ℝ):ℝ×ℝ:=o+r•(hi Q.domain-mid Q.domain)

theorem domain_strict (Q:Query)(o:ℝ×ℝ){r s:ℝ}(lt:r<s):
    strictBox (Dlow Q o r) (Dhigh Q o r) (Dlow Q o s) (Dhigh Q o s):=by
  obtain ⟨lx,hx,ly,hy⟩:=room_kernel Q.proper
  dsimp [strictBox,Dlow,Dhigh]
  exact ⟨by nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr lx)],
    by nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr hx)],
    by nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr ly)],
    by nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr hy)]⟩

structure MeshRead (Q:Query)(o:ℝ×ℝ)(r w:ℝ) where
  sites:ℕ→Set Site
  ports:Bool→ℕ→Set Site
  room_buffer:BufferedRoom mesh sites (Dlow Q o r) (Dhigh Q o r)
  ports_buffer:∀k,BufferedRoom mesh (ports k) (Lcorner Q o r w k) (Hcorner Q o r w k)

namespace MeshRead
variable {Q:Query}{o:ℝ×ℝ}{r s w v:ℝ}

def vote (X:MeshRead Q o r w)(n:ℕ):Set Config:=
  colourCross (X.sites n) (X.ports false n) (X.ports true n) Q.colour

theorem measured (X:MeshRead Q o r w)(n:ℕ):MeasurableSet (X.vote n):=measurable_colourCross ..

theorem below (X:MeshRead Q o r w)(Y:MeshRead Q o s v)(rs:r<s)
    (nest:∀k,strictBox (Lcorner Q o r w k) (Hcorner Q o r w k) (Lcorner Q o s v k) (Hcorner Q o s v k)):
    ∀ᶠ n in atTop,X.vote n⊆Y.vote n:=by
  have cmp {A B:ℕ→Set Site}{a b c d:ℝ×ℝ}(left:BufferedRoom mesh A a b)
      (right:BufferedRoom mesh B c d)(h:strictBox a b c d):∀ᶠn in atTop,A n⊆B n:=
    nested_buffered left right h.1 h.2.1 h.2.2.1 h.2.2.2
  filter_upwards [cmp X.room_buffer Y.room_buffer (domain_strict Q o rs),
    cmp (X.ports_buffer false) (Y.ports_buffer false) (nest false),
    cmp (X.ports_buffer true) (Y.ports_buffer true) (nest true)] with n vd lp rp
  rintro ω ⟨i,hi,j,hj,path⟩
  exact ⟨i,lp hi,j,rp hj,path.mono (inter_subset_inter vd Subset.rfl)⟩

def canonical {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}{F:ℕ→Ω→Config}
    (Q:Query)(o:ℝ×ℝ)(r w:ℝ)(pw:0<w)
    (D:OrdinaryRectangle μ F (Dlow Q o r) (Dhigh Q o r) Q.colour):MeshRead Q o r w where
  sites:=D.sites
  ports:=fun i n=>softPort (mesh n) (centeredLow Q o r i) (centeredHigh Q o r i) w
  room_buffer:=D.geometry
  ports_buffer:=fun _=>soft_buffered mesh _ _ pw

end MeshRead

#print axioms domain_strict
#print axioms MeshRead.below
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
