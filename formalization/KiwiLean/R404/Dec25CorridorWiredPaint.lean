import KiwiLean.R404.Dec25CorridorPaintedDomain
import KiwiLean.R404.RingWiredOracle

/-! Exact simultaneous exterior record for every fixed assignment of
the mark-center colors. On each annulus the signals are unmodified,
single-color walks in the exterior with no paint present. Changing the
assignment is carried out only by a Boolean graph formula. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set RimRead
open scoped Classical

private theorem mem_filled {ι:Type*}(C:ι→Set Site)(W:Set Site)(l:List ι)(z:Site):
    z∈filled C W l ↔ z∈W ∨ ∃i∈l,z∈C i:=by
  induction l with
  | nil => simp [filled]
  | cons i l ih => simp only [filled,mem_union,ih,List.mem_cons]; aesop

def enabledPaint {A:Finset Site}(σ:A→Bool)(b:Bool):List A :=
  Finset.univ.toList.filter (fun i=>σ i==b)

theorem paint_domain_filled {A:Finset Site}{r:ℕ}(σ:A→Bool)(u:Config)(b:Bool)(D:Set Site)
    (apart:∀i j:A,i≠j→2*r<latticeDist i.val j.val):
    {z|z∈D ∧ fixedCoat A r σ u z=b}=
      filled (clippedPieces A r D) (paintExteriorColor A r u b D) (enabledPaint σ b):=by
  rw [fixedCoat_color_in_domain σ u b D apart]
  ext z
  simp only [mem_union,mem_iUnion,mem_filled,enabledPaint,List.mem_filter,Finset.mem_toList,
    Finset.mem_univ,true_and,beq_iff_eq]
  aesop

def paintBank {ι:Type*}(C:ι→Set Site)(P Q:Set Site):Bool⊕ι→Set Site
  | .inl false=>P
  | .inl true=>Q
  | .inr i=>shore (C i)

def paintedOracle {A:Finset Site}(C:A→Set Site)(W P Q:Set Site)(s:A→Bool)(b:Bool):Prop :=
  oracle Sum.inr (fun j i=>(paintBank C P Q j∩C i).Nonempty)
    (fun j k=>across W (paintBank C P Q j) (paintBank C P Q k))
    (enabledPaint s b) (.inl false) (.inl true)

theorem annular_paint_oracle {A:Finset Site}{r t s:ℕ}{c:Site}(mem:c∈A)(rs:r≤s)
    (sep:∀i j:A,i≠j → (r+s) < latticeDist i.val j.val)
    (u:Config)(P Q:Set Site)(σ:A→Bool)(b:Bool):
    let D:=boxAround c t \ boxAround c s
    across {z|z∈D ∧ fixedCoat A r σ u z=b} P Q ↔
      paintedOracle (clippedPieces A r D) (paintExteriorColor A r u b D) P Q σ b:=by
  intro D
  let C:=clippedPieces A r D
  let W:=paintExteriorColor A r u b D
  have apart:∀i j:A,i≠j→2*r<latticeDist i.val j.val:=by
    intro i j ij
    have := sep i j ij
    omega
  rw [paint_domain_filled σ u b D apart]
  exact oracle_iff C (paintBank C P Q) Sum.inr W
    (fun i _ hx _ hy=>annular_pieces_connected mem rs sep i hx hy)
    (fun _=>rfl) (enabledPaint σ b) (.inl false) (.inl true)

#print axioms annular_paint_oracle
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
end
