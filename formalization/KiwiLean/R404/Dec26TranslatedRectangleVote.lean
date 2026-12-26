import KiwiLean.R404.Dec26BufferedRectangleVote
import KiwiLean.R404.Dec26MovingRectanglePorts
import KiwiLean.R404.Dec26OpenPairRead

/-! The two concrete specializations used in the ordinary rectangle
comparison: a lattice translate of a canonical bounded-domain read,
and the actual unshifted integer query observed on a cofinal submesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead
open scoped Topology Classical
namespace MeshRead

variable {Q:Query}{r w:ℝ}

def shift (X:MeshRead Q 0 r w)(c:ℝ×ℝ):MeshRead Q c r w where
  sites:=fun n=>sitesTranslated (roundedOrigin (mesh n) c) (X.sites n)
  ports:=fun k n=>sitesTranslated (roundedOrigin (mesh n) c) (X.ports k n)
  room_buffer:=by
    simpa only [Dlow,Dhigh,zero_add] using
      translated_buffered X.room_buffer _ (physical_center_shift c)
  ports_buffer:=by
    intro k
    have H:=translated_buffered (X.ports_buffer k) _ (physical_center_shift c)
    simpa only [Lcorner,Hcorner,centeredLow,centeredHigh,zero_add,add_sub_assoc,add_assoc] using H

theorem shift_price {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω){p:Set.Icc (0:ℝ) 1}(F:ℕ→Ω→Config)
    (mp:∀n,MeasurePreserving (F n) μ (siteLaw p))(X:MeshRead Q 0 r w)(c:ℝ×ℝ)(n:ℕ):
    μ.real (F n ⁻¹' (X.shift c).vote n)=μ.real (F n ⁻¹' X.vote n):=
  translated_local_bracket_price μ (F n) (mp n) _ _ _ _ _

def original (Q:Query){s d:ℝ}(sp:0≤s)(one:s≤1)(dp:0<d):MeshRead Q (s•mid Q.domain) s (s*d) where
  sites:=fun n=>(room Q.domain (subMesh s n)).sites
  ports:=fun i n=>openPort (Q.bank i) (subMesh s n) d
  room_buffer:=by
    have e (v:ℝ×ℝ) : s • mid Q.domain + s • (v - mid Q.domain) = s • v := by rw [smul_sub]; abel
    simpa only [Dlow,Dhigh,e] using raw_submesh_buffered Q.domain sp one
  ports_buffer:=by
    intro i
    have e (v:ℝ×ℝ) : s • mid Q.domain + s • (v - mid Q.domain) = s • v := by rw [smul_sub]; abel
    simpa only [Lcorner,Hcorner,centeredLow,centeredHigh,e] using
      raw_port_buffered (Q.bank i) sp one dp

theorem original_vote (Q:Query){s d:ℝ}(sp:0≤s)(one:s≤1)(dp:0<d)(n:ℕ):
    (original Q sp one dp).vote n=Q.openAt d d (subMesh s n):=rfl

end MeshRead

#print axioms MeshRead.shift_price
#print axioms MeshRead.original_vote
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
