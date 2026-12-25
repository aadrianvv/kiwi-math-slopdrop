import KiwiLean.R404.Dec25CorridorArmInnerOrder
import KiwiLean.R404.Dec25CorridorArmWires
import KiwiLean.R404.Dec25CorridorFaceCylinder
import KiwiLean.R404.Dec25CorridorAnnularSlack

/-! Sliding a real mesh annulus in one and the same experiment. Two
positive-width strict changes, enlarging the inner square and reducing
the outer disk, absorb the last cell, the rounded center, and all four
uncolored face contacts. A single exceptional set suffices for both
the literal and ranked tests; only ordinary critical one-arm is priced. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Rim Clock
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical

private theorem joinShift (a b:Site)(u:Config):
    shiftConfig (b-a) (shiftConfig a u)=shiftConfig b u:=by
  funext z
  change u (a+(b-a+z))=u (b+z)
  congr 1
  abel

theorem face_slide (charts:DomainCharts)
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    {i j v u:ℝ}(ip:0 < i)(ij:i < j)(wide:2*j < v)(vu:v < u)
    (a b:ℕ→Site)(C:ℕ)(close:∀n,latticeDist (a n) (b n)≤C)
    {ε:ℝ}(ep:0 < ε):
    ∀ᶠ n in atTop,∃ E:Set Config,MeasurableSet E ∧ (siteLaw critical).real E≤ε ∧
       ((shiftConfig (a n))⁻¹'(faceDisk (u*R n) ⌊i*R n⌋₊ ∪ Rim.radial (u*R n) ⌊i*R n⌋₊)
        ⊆ ((shiftConfig (b n))⁻¹'(faceDisk (v*R n) ⌊j*R n⌋₊ ∩ Rim.radial (v*R n) ⌊j*R n⌋₊))∪E):=by
  obtain ⟨B,hB,price⟩:=microscopic_corner_tails (show 0 < ε/2 by linarith)
  let m:ℝ:=(u+v)/2
  have vm:v < m:=by dsimp [m];linarith
  have mu:m < u:=by dsimp [m];linarith
  have sl:=annular_slack R rp inf ip ij wide vm C B a b close
  filter_upwards [sl,eventual_linear_clearance R inf mu 1] with n ok cut
  let s:=⌊i*R n⌋₊
  let t:=⌊j*R n⌋₊
  let U:=u*R n
  let V:=v*R n
  let c:=b n-a n
  obtain ⟨sp,inner,room,outer,wideS,wideT⟩:=ok
  have sp':1≤s:=sp
  have tp:1≤t:=by dsimp only [s,t] at *;omega
  have inner':s+latticeDist 0 c≤t:=by
    have d:latticeDist 0 c=latticeDist (a n) (b n):=by
      rw [show c= -(a n)+b n by dsimp [c];abel]
      simpa only [neg_add_cancel] using latticeDist_add_left (-(a n)) (a n) (b n)
    rwa [d]
  have dist:latticeDist 0 c=latticeDist (a n) (b n):=by
    rw [show c= -(a n)+b n by dsimp [c];abel]
    simpa only [neg_add_cancel] using latticeDist_add_left (-(a n)) (a n) (b n)
  have old:2*((s:ℝ)+2+B) < U-1:=by dsimp only [s,U];linarith only [wideS,cut]
  have new:2*((t:ℝ)+2+B) < V:=wideT
  obtain ⟨Ea,ma,pa,ca⟩:=price old
  obtain ⟨Eb,mb,pb,cb⟩:=price new
  let E:=(shiftConfig (a n))⁻¹'Ea∪(shiftConfig (b n))⁻¹'Eb
  have ap:=measurePreserving_shiftConfig critical (a n)
  have bp:=measurePreserving_shiftConfig critical (b n)
  refine ⟨E,(ap.measurable ma).union (bp.measurable mb),?_,?_⟩
  · have l:=ap.measureReal_preimage ma.nullMeasurableSet
    have r:=bp.measureReal_preimage mb.nullMeasurableSet
    have union:=measureReal_union_le (μ:=siteLaw critical) ((shiftConfig (a n))⁻¹'Ea) ((shiftConfig (b n))⁻¹'Eb)
    change (siteLaw critical).real ((shiftConfig (a n))⁻¹'Ea)=(siteLaw critical).real Ea at l
    change (siteLaw critical).real ((shiftConfig (b n))⁻¹'Eb)=(siteLaw critical).real Eb at r
    rw [l,r] at union
    dsimp only [E]
    linarith only [union,pa,pb]
  intro w yes
  by_cases bad:w∈E
  · exact Or.inr bad
  have cleanA:shiftConfig (a n) w∉Ea:=fun h=>bad (Or.inl h)
  have cleanB:shiftConfig (b n) w∉Eb:=fun h=>bad (Or.inr h)
  have Bpos:(0:ℝ)≤B:=Nat.cast_nonneg _
  have nearS:2*((s:ℝ)+2) < U-1:=by linarith only [Bpos,old]
  have nearT:2*((t:ℝ)+2) < V:=by linarith only [Bpos,new]
  have innerr:2*((t:ℝ)+1+latticeDist 0 c)+1 < U-1:=by
    rw [dist];dsimp only [t,U];linarith only [room,cut]
  have farther:V+euclideanRadius c≤U-1:=by dsimp only [c,U,V];linarith only [outer,cut]
  have result (d:ℝ)(w₁:2*((t:ℝ)+1+latticeDist 0 c)+1 < d)(w₂:V+euclideanRadius c≤d)
      (A:shiftConfig (a n) w∈Rim.radial d s): Nonempty (InnerOrdered t {q|V≤euclideanRadius q} (shiftConfig (b n) w)):=by
    have H:=radial_shifted_ordered c tp inner' w₁ w₂ A
    simpa only [c,joinShift,Clock.diskExit] using H
  have target:Nonempty (InnerOrdered t {q|V≤euclideanRadius q} (shiftConfig (b n) w)):=by
    rcases yes with source|source
    · obtain ⟨A⟩:=faces_to_ordered (O:={q|euclideanRadius q < U}) (s:=s) (r:=U) (fun _ hz=>hz) source
      apply result (U-1) innerr farther
      exact included charts nearS (ordered_free_fill A (ca _ A cleanA))
    exact result U (by linarith only [innerr]) (by linarith only [farther]) source
  obtain ⟨A⟩:=target
  apply Or.inl
  have clean:=cb _ A cleanB
  exact ⟨ordered_to_faces (face_inner (by linarith only [nearT])) (fun _ h=>h) A clean,
    included charts nearT (ordered_free_fill A clean)⟩

#print axioms face_slide
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
