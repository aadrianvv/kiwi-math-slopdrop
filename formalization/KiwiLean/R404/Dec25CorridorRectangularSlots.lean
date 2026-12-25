import KiwiLean.R404.Dec25CorridorSplitPortGeometry
import KiwiLean.R404.Dec25CorridorSlotProjection

/-! No per-slot probability or crossing convergence is assumed. The only
random input to a finite rectangular panel is ordinary *unmarked*
fixed-domain component matching. All remaining conditions concern
lattice rectangles, their limiting coordinates, and an unconditional
gap/overlap estimate supplied by the physical gate geometry. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
variable {I:Type*}

def selectPort (L:Bool)(P Q:Rect)(V:I→Rect):Slot I→Rect
  | .inl _ => if L then P else Q
  | .inr (.inl i) => if L then P else V i
  | .inr (.inr (.inl i)) => if L then V i else Q
  | .inr (.inr (.inr (i,j))) => if L then V i else V j

theorem selectPort_sites (P Q:Rect)(V:I→Rect)(s:Slot I):
    (selectPort true P Q V s).sites=childLeft P.sites (fun i=>(V i).sites) s ∧
    (selectPort false P Q V s).sites=childRight Q.sites (fun i=>(V i).sites) s:=by
  rcases s with b|i|j|⟨i,j⟩ <;> exact ⟨rfl,rfl⟩

theorem rectangular_slots {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (D:ℕ→Bool→Rect)(P Q:ℕ→Rect)(V:ℕ→I→Rect)(side:I→Bool)(active:ℕ→I→Prop)(A:I→Prop)
    (stable:∀ᶠ n in atTop,∀i,active n i↔A i)
    (col:Bool){g:ℝ}(gp:0<g){e:ℕ→ℝ}(vanish:Tendsto e atTop (𝓝 0))
    (L H:Bool→ℝ×ℝ)(dl:∀b,PortLimit R (fun n=>D n b) (L b) (H b))
    (ends:∀j:Slot I,usedSlot A side j→∀b,
      let T:=fun n=>selectPort b (P n) (Q n) (V n) j
      (∃a h:ℝ×ℝ,PortLimit R T a h) ∧ StableClip T (fun n=>D n (childSide side j)))
    (dichotomy:∀ᶠ n in atTop,∀j:Slot I,usedSlot (active n) side j→
      let S:=(D n (childSide side j)).sites
      let X:=childLeft (P n).sites (fun i=>(V n i).sites) j
      let Y:=childRight (Q n).sites (fun i=>(V n i).sites) j
      (∀a∈X∩S,∀b∈Y∩S,g<(latticeDist a b:ℝ)/R n) ∨ (siteLaw critical).real (colourCross S X Y col)ᶜ≤e n)
    (cck:∀b o,aboutKernel o (L b) (H b)→FixedRectComponents μ F R o (L b) (H b) col ((g/2)/8)):
    ∀j:Slot I,eventCauchy μ (fun n=>{x|oppositeReads side (bits
      (fun b=>(D n b).sites∩{z|F n x z=col}) (P n).sites (Q n).sites
      (maskedPatch (active n) (fun i=>(V n i).sites)) side) j=true}):=by
  apply cauchy_used_children μ (fun n x b=>(D n b).sites∩{z|F n x z=col})
    (fun n=>(P n).sites) (fun n=>(Q n).sites) (fun n i=>(V n i).sites) side active A stable
  intro j use
  let S:=fun n=>D n (childSide side j)
  let X:=fun n=>selectPort true (P n) (Q n) (V n) j
  let Y:=fun n=>selectPort false (P n) (Q n) (V n) j
  have eq(n:ℕ): (X n).sites=childLeft (P n).sites (fun i=>(V n i).sites) j ∧
      (Y n).sites=childRight (Q n).sites (fun i=>(V n i).sites) j:=selectPort_sites .. 
  obtain ⟨⟨a,b,xl⟩,xs⟩:=ends j use true
  obtain ⟨⟨c,d,yl⟩,ys⟩:=ends j use false
  have dec:∀ᶠ n in atTop,
      (∀x∈((X n).clip (S n)).sites,∀y∈((Y n).clip (S n)).sites,g<(latticeDist x y:ℝ)/R n) ∨
      (siteLaw critical).real (colourCross (S n).sites (X n).sites (Y n).sites col)ᶜ≤e n:=by
    filter_upwards [dichotomy,stable] with n ok st
    have uj:usedSlot (active n) side j:=by
      rcases j with b|i|i|⟨i,j⟩
      · trivial
      · exact (st _).mpr use
      · exact (st _).mpr use
      exact ⟨use.1,(st _).mpr use.2.1,(st _).mpr use.2.2⟩
    simpa only [Rect.clip_sites,(eq n).1,(eq n).2,S] using ok j uj
  apply eventCauchy_congr (B:=fun n=>F n ⁻¹' colourCross (S n).sites (X n).sites (Y n).sites col) _
    (rectangle_gap_or_hit μ F mp S X Y R rp inf (dl _) xl yl gp col xs ys vanish dec (cck _))
  apply Eventually.of_forall
  intro n
  ext x
  simp only [mem_preimage,colourCross,mem_ofPred_eq,(eq n).1,(eq n).2,S]

#print axioms selectPort_sites
#print axioms rectangular_slots
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
