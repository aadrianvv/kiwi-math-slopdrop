import KiwiLean.R404.Dec26OrdinarySlopeGeometry
import KiwiLean.R404.Dec26RawRoomBuffer

/-! The three underlying sets of a terminal query (room, first bank,
second bank) are genuine buffered digitizations. In particular the
alternative reference width can be chosen in a fresh neighbourhood,
not assumed to be a predetermined continuity value. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter KiwiLean.R404.GPSRoom
open scoped Topology

theorem raw_port_buffered (P:Rect){s d:ℝ}(sp:0≤s)(one:s≤1)(dp:0<d):
    BufferedRoom mesh (fun n=>openPort P (subMesh s n) d)
      (s•lo P-(s*d,s*d)) (s•hi P+(s*d,s*d)):=by
  let L:=fun n=>(rawRate s n)•lo P-(rawRate s n*d,rawRate s n*d)
  let U:=fun n=>(rawRate s n)•hi P+(rawRate s n*d,rawRate s n*d)
  have rate:=rawRate_limit sp one
  have lower:Tendsto L atTop (𝓝 (s•lo P-(s*d,s*d))):=
    (rate.smul tendsto_const_nhds).sub ((rate.mul_const d).prodMk_nhds (rate.mul_const d))
  have upper:Tendsto U atTop (𝓝 (s•hi P+(s*d,s*d))):=
    (rate.smul tendsto_const_nhds).add ((rate.mul_const d).prodMk_nhds (rate.mul_const d))
  have eq:(fun n=>openPort P (subMesh s n) d)=fun n=>axialAt (mesh n) ⁻¹'
    (Ioo (L n).1 (U n).1 ×ˢ Ioo (L n).2 (U n).2):=by
    funext n;ext z
    simpa [L,U,scalarPort] using actual_dilated_port (P:=P) dp s n (0,0) z
  rw [eq]
  exact open_buffered mesh L U _ _ lower upper

theorem physical_center_shift (o:ℝ×ℝ):Tendsto (fun n=>axialAt (mesh n) (roundedOrigin (mesh n) o)) atTop (𝓝 o):=
  (rounded_axis_limit o.1).prodMk_nhds (rounded_axis_limit o.2)

private theorem open_strict_in_width (Q:Query)(o:ℝ×ℝ){r q:ℝ}(i:Bool)
    {l h L H:ℝ×ℝ}
    (inner:strictBox l h (Lcorner Q o r q i) (Hcorner Q o r q i))
    (outer:strictBox (Lcorner Q o r q i) (Hcorner Q o r q i) L H):
    ∀ᶠw in 𝓝 q, strictBox l h (Lcorner Q o r w i) (Hcorner Q o r w i) ∧
      strictBox (Lcorner Q o r w i) (Hcorner Q o r w i) L H:=by
  dsimp only [strictBox,Lcorner,Hcorner,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at *
  apply Filter.Eventually.and <;>
    repeat' first | apply Filter.Eventually.and | apply Filter.Tendsto.eventually_const_lt | apply Filter.Tendsto.eventually_lt_const
  all_goals first | exact tendsto_const_nhds.sub tendsto_id | exact tendsto_const_nhds.add tendsto_id | tauto

theorem good_reference_width {Ω:Type*}[MeasurableSpace Ω](μ:MeasureTheory.Measure Ω)[MeasureTheory.SFinite μ]
    (score:Ω→ℝ)(m:Measurable score)(Q:Query)(o:ℝ×ℝ)(r:ℝ){a b q:ℝ}
    (small:a<q)(big:q<b)(lowerLo lowerHi upperLo upperHi:Bool→ℝ×ℝ)
    (below:∀i,strictBox (lowerLo i) (lowerHi i) (Lcorner Q o r q i) (Hcorner Q o r q i))
    (above:∀i,strictBox (Lcorner Q o r q i) (Hcorner Q o r q i) (upperLo i) (upperHi i)):
    ∃w∈Ioo a b,(∀ᵐx ∂μ,score x≠w) ∧ ∀i,
      strictBox (lowerLo i) (lowerHi i) (Lcorner Q o r w i) (Hcorner Q o r w i) ∧
      strictBox (Lcorner Q o r w i) (Hcorner Q o r w i) (upperLo i) (upperHi i):=by
  have e:=Filter.eventually_all.mpr (fun i=>open_strict_in_width Q o i (below i) (above i))
  have box:∀ᶠw in 𝓝 q,w∈Ioo a b:=isOpen_Ioo.mem_nhds ⟨small,big⟩
  obtain ⟨w,⟨range,h⟩,regular⟩:=regular_reference μ score m (box.and e)
  exact ⟨w,range,regular,h⟩

#print axioms raw_port_buffered
#print axioms physical_center_shift
#print axioms good_reference_width
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
