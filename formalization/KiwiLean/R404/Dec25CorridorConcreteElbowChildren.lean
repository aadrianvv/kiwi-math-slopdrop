import KiwiLean.R404.Dec25CorridorElbowCatalog
import KiwiLean.R404.Dec25CorridorElbowSlotRates

/-! No matrix/test stability is assumed in this gluing step. The finite
queries are supplied by the two ordinary component ensembles; the only
per-coarsening compatibility is now a finite list of scalar comparisons. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical

theorem concrete_elbow_children {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)[IsFiniteMeasure μ]
    {I:Bool→Type*}[∀b,Fintype (I b)] (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (U P Q:ℕ→Rect)(c:ℕ→Site)(z:Bool→ℝ)(q:Quadrant)(color:Bool)
    (cv:∀b,Tendsto (fun n=>(axisCoord b (c n):ℝ)/R n) atTop (𝓝 (z b)))
    (x:ℕ→∀b:Bool,I b→ℤ)(v:∀b:Bool,I b→ℝ)
    (cx:∀b j,Tendsto (fun n=>(x n b j:ℝ)/R n) atTop (𝓝 (v b j)))
    (L M:Bool→ℝ×ℝ)(dl:∀b,PortLimit R (fun n=>elbowRect (U n) (c n) q b) (L b) (M b))
    (pc:∀b,ReadablePort R P (fun n=>elbowRect (U n) (c n) q b))
    (qc:∀b,ReadablePort R Q (fun n=>elbowRect (U n) (c n) q b))
    (A:ℕ)(p B:ℝ)(bp:0<B)
    (regular:∀ᶠ m:ℕ in atTop,
      let s:=1/(m:ℝ)^9
      let w:=s+1/(m:ℝ)
      let V:=fun b=>latchSlope (z b) (signAxis q b) m
      (∀(side child b:Bool)(j:ℕ),let t:=if b=side then V b else p+(j:ℝ)*s
        realAxis b (L child)≠t ∧ t≠realAxis b (M child)) ∧
      (∀(side:Bool)(j:ℕ)(u:ℝ),u=V (!side) ∨ (∃i,u=v (!side) i) →
        let y:=p+(j:ℝ)*s; u≠y-w ∧ y+w≠u))
    (fd:∀ᶠ n in atTop,∀b,FixedBy (Finset.univ.image (x n false)) (Finset.univ.image (x n true))
       (elbowRect (U n) (c n) q b).sites)
    (frames:∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,ElbowFrame (U n) (c n) q
      (fun b=>Finset.univ.image (x n b)) (fun _=>⌊p*R n⌋)
      (cellsAt (R n) (1/(m:ℝ)^9)) (cellsAt (R n) (1/(m:ℝ))) (cellsAt (R n) B)
      (A*m^9) (P n).sites (Q n).sites)
    (cck:∀b o e,0<e→aboutKernel o (L b) (M b)→FixedRectComponents μ F R o (L b) (M b) color e):
    ∀ᶠ m:ℕ in atTop,∀j:Slot (Bool×Fin (A*m^9)),eventCauchy μ (fun n=>{ω|
      let r:=cellsAt (R n) (1/(m:ℝ)^9)
      let h:=cellsAt (R n) (1/(m:ℝ))
      elbowBits (U n) (c n) q (fun b=>Finset.univ.image (x n b)) (fun _=>⌊p*R n⌋)
        r h (3*(h+1)) (A*m^9) (P n).sites (Q n).sites color (F n ω) j=true}):=by
  filter_upwards [regular,frames,concrete_slot_rates R rp inf bp] with m reg frame rates
  let s:=1/(m:ℝ)^9
  let t:=1/(m:ℝ)
  let r:=fun n=>cellsAt (R n) s
  let h:=fun n=>cellsAt (R n) t
  let d:=(t-s)/2
  change 0<d/2 ∧ _ at rates
  have rr:Tendsto (fun n=>(r n:ℝ)/R n) atTop (𝓝 s):=cellsAt_scaled R rp inf (by positivity)
  have hh:Tendsto (fun n=>(h n:ℝ)/R n) atTop (𝓝 t):=cellsAt_scaled R rp inf (by positivity)
  have ww:Tendsto (fun n=>((r n+(h n+1)+2:ℕ):ℝ)/R n) atTop (𝓝 (s+t)):=by
    convert (rr.add hh).add (scaled_constant R inf 3) using 1
    · funext n
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,←add_div]
      ring
    · simp
  have sh:=latch_mesh_limits R rp inf c z q cv m
  have caps:=fixed_gate_catalog (N:=A*m^9) R rp U c q (fun n=>(P n).sites) (fun n=>(Q n).sites)
    (fun n _=>⌊p*R n⌋) r h (fun n=>cellsAt (R n) B) x v cx frame fd L M dl (fun _=>p)
    (fun b=>latchSlope (z b) (signAxis q b) m) s (s+t) (fun _=>floor_signed_scaled R rp inf p)
    rr ww (fun b=>(sh b).1) (fun b=>(sh b).2) (fun i child b=>reg.1 i.1 child b i.2.val)
    (fun i u hu=>reg.2 i.1 i.2.val u hu)
  obtain ⟨on,stable,gates⟩:=caps
  exact elbow_panel_from_components μ F mp R rp inf U c q P Q
    (fun n b=>Finset.univ.image (x n b)) (fun n _=>⌊p*R n⌋) r h (fun n=>cellsAt (R n) B)
    (fun n=>cellsAt (R n) d) (A*m^9) color rates.1 rates.2.2 rates.2.1 frame fd L M dl on stable
    pc qc gates (fun b o ho=>cck b o _ (by have p:=rates.1;positivity) ho)

#print axioms concrete_elbow_children
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
