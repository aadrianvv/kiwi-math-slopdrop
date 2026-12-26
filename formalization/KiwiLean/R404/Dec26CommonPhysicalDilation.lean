import KiwiLean.R404.Dec24ActualLatentCritical
import KiwiLean.R404.Dec26DilatedIntegerMesh

/-! The common CCK regular dilation moves a microscopic board, not the
underlying critical configuration. Its ORIGINAL parametrized-quad state
still converges on that very same sample, to the actual continuously
dilated state. No scale invariance in law is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter TopologicalSpace MeasureTheory GPSBoundary DiskThreshold
open scoped Topology Classical
variable [MetrizableSpace Bound]

theorem coupled_full_state_at_submesh {s:ℝ}(sp:0<s)(one:s≤1)
    (w:ℕ→Config)(S:Bound)(con:Tendsto (fun n=>boundaryFullEncode (mesh n) (mesh_pos n) (w n)) atTop (𝓝 S)):
    Tendsto (fun n=>boundaryFullEncode (mesh (subMesh s n)) (mesh_pos _) (w n)) atTop
      (𝓝 (dilateBound ⟨s⁻¹, inv_pos.mpr sp⟩ S)):=by
  let d:Factor:=⟨s⁻¹,inv_pos.mpr sp⟩
  let c (n:ℕ):Factor:=⟨s/rawRate s n,div_pos sp (rawRate_pos ..)⟩
  have unit:Tendsto c atTop (𝓝 ⟨1,zero_lt_one⟩):=by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n=>s/rawRate s n) atTop (𝓝 1)
    have hd := (tendsto_const_nhds (x:=s)).div (rawRate_limit sp.le one) sp.ne'
    rw [div_self sp.ne'] at hd
    exact hd.congr (fun _=>rfl)
  have fixed:=((continuous_dilateBound_fixed d).tendsto S).comp con
  have all:=cofinal_dilateBound c unit _ _ fixed
  apply all.congr
  intro n
  change dilateBound (c n) (dilateBound d (boundaryFullEncode (mesh n) (mesh_pos n) (w n)))=
    boundaryFullEncode (mesh (subMesh s n)) (mesh_pos _) (w n)
  rw [←mul_dilateBound]
  have eqn:(mulFactor (c n) d).val*mesh (subMesh s n)=mesh n:=by
    change s/(mesh (subMesh s n)/mesh n)*s⁻¹*mesh (subMesh s n)=mesh n
    field_simp [sp.ne',(mesh_pos n).ne',(mesh_pos (subMesh s n)).ne']
  simpa only [eqn] using boundaryFullEncode_dilate (mulFactor (c n) d) (mesh_pos (subMesh s n)) (w n)

#print axioms coupled_full_state_at_submesh
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
