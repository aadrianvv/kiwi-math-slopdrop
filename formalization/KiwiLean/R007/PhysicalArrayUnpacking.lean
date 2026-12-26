import KiwiLean.R007.WholeDyadicAddresses
import KiwiLean.R007.IndependentPacketCurry
import KiwiLean.R007.IndependentPacketZip
/-! Remove the administrative packet coordinates: the decoded arrays are two
ordinary independent full arrays on Fin m. The permutation sends the physical
integer i to index i-1, including the final truncated block. Therefore ANY
measurable event of the original arrays, not only a cut on one block, can be
tested on the exact common coupling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

def zeroCellAddress {m:ℕ}(hm:0<m)(j:Σ b:PacketIndex m, Fin (packetCount b)):Fin m:=
  ⟨cellAddress j-1,by
     obtain ⟨h,n⟩:=(cellAddress_range hm (cellAddress j)).1 ⟨j,rfl⟩
     omega⟩
theorem zeroCell_succ {m:ℕ}(hm:0<m)(j:Σ b:PacketIndex m,Fin (packetCount b)):
    (zeroCellAddress hm j).val+1=cellAddress j:=by
  change cellAddress j-1+1=_
  obtain ⟨h,_⟩:=(cellAddress_range hm (cellAddress j)).1 ⟨j,rfl⟩
  omega

def physicalIndexEquiv {m:ℕ}(hm:0<m):(Σ b:PacketIndex m,Fin (packetCount b)) ≃ Fin m:=
  Equiv.ofBijective (zeroCellAddress hm) <| by
    constructor
    · intro i j e
      apply cellAddress_injective m
      exact (zeroCell_succ hm i).symm.trans ((congrArg (fun z:Fin m=>z.val+1) e).trans (zeroCell_succ hm j))
    · intro i
      obtain ⟨j,h⟩:=(cellAddress_range hm (i.val+1)).2 ⟨Nat.succ_pos _,i.isLt⟩
      refine ⟨j,Fin.ext ?_⟩
      have:=zeroCell_succ hm j
      omega

def unpackPhysical {m:ℕ}(hm:0<m){Y:Type*}[MeasurableSpace Y]:
    ((b:PacketIndex m)→Fin (packetCount b)→Y) ≃ᵐ (Fin m→Y):=
  (packetCurry (B:=PacketIndex m) (I:=fun b=>Fin (packetCount b)) (Y:=Y)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _:Fin m=>Y) (physicalIndexEquiv hm))

theorem unpack_actual_arrays {m:ℕ}(hm:0<m){Y:Type*}[MeasurableSpace Y](μ:Fin m→Measure Y)
    [∀i,IsProbabilityMeasure (μ i)]:
    let H:=fun b:PacketIndex m=>Measure.pi fun i:Fin (packetCount b)=> μ (zeroCellAddress hm ⟨b,i⟩)
    MeasurePreserving
       (fun z:(b:PacketIndex m)→((Fin (packetCount b)→Y)×(Fin (packetCount b)→Y))=>
          (unpackPhysical hm (fun b=>(z b).1),unpackPhysical hm (fun b=>(z b).2)))
       (Measure.pi (fun b=>(H b).prod (H b))) ((Measure.pi μ).prod (Measure.pi μ)):=by
  intro H
  let _ (b:PacketIndex m):IsProbabilityMeasure (H b):=by dsimp only [H];infer_instance
  have P:MeasurePreserving (unpackPhysical (Y:=Y) hm) (Measure.pi H) (Measure.pi μ):=
    (measurePreserving_piCongrLeft μ (physicalIndexEquiv hm)).comp
      (independent_packet_curry (fun b (i:Fin (packetCount b))=>μ (zeroCellAddress hm ⟨b,i⟩))).symm
  exact (P.prod P).comp (split_packet_product H H)
#print axioms unpack_actual_arrays
end KiwiLean.R007.BlockApprox
