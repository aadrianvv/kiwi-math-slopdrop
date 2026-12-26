import KiwiLean.R007.GibbsDyadicRate
import KiwiLean.R007.LowDyadicTransfer
import KiwiLean.R007.MarkedDyadicPath
/-! Genuine finite Durfee gaps decompose into the local weighted coupling
errors, including both endpoint cells. This identifies the statistic compared
under the true marginal; no new model or cutoff in the queried cut k. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockFourier KiwiLean.R007.Switch

theorem unpack_eval {m:ℕ}(hm:0<m){Y:Type*}[MeasurableSpace Y]
    (x:(b:PacketIndex m)→Fin (packetCount b)→Y)(j:Σ b:PacketIndex m, Fin (packetCount b)):
    unpackPhysical hm x (physicalIndexEquiv hm j)=x j.1 j.2:=by
  change MeasurableEquiv.piCongrLeft (fun _:Fin m=>Y) (physicalIndexEquiv hm) ((packetCurry (B:=PacketIndex m) (I:=fun b=>Fin (packetCount b)) (Y:=Y)).symm x) (physicalIndexEquiv hm j)=_
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem unpacked_packet_discrepancy {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(k:ℕ)
    (x:(b:PacketIndex m)→Fin (packetCount b)→ℕ)
    (g:(b:PacketIndex m)→Fin (packetCount b)→ℝ):
    discrepancy mp 0 (unpackPhysical hm x) (unpackPhysical hm g) k=
    ∑b:PacketIndex m,∑i∈range (packetCount b),rowWeight k (packetStart b) i*
      observedError (packetHeat M b) (packetHeat_pos mp b) (x b) (g b) i:=by
  let f:=fun j:Fin m=> cutW k j.val*(cellSize M j.val*centeredGeo (geomSuccess (boltzTilt M mp) j.val)
        (unpackPhysical hm x j)-unpackPhysical hm g j)
  change ∑j:Fin m,cutW k (0+j.val)*_ = _
  simp only [Nat.zero_add]
  change ∑j:Fin m,f j=_
  rw [←(physicalIndexEquiv hm).sum_comp f,Fintype.sum_sigma]
  refine sum_congr rfl fun b _=>?_
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _=>?_
  let j:Σ b:PacketIndex m,Fin (packetCount b):=⟨b,i⟩
  have E:(physicalIndexEquiv hm j).val+1=packetStart b+i.val:=zeroCell_succ hm j
  have D:((physicalIndexEquiv hm j).val:ℝ)+1=((packetStart b+i.val:ℕ):ℝ):=by exact_mod_cast E
  have C:expSuccess (packetHeat M b i.val) (packetHeat_pos mp b i.val)=
      geomSuccess (boltzTilt M mp) (physicalIndexEquiv hm j).val:=canonical_packet_success hm mp b i
  change f (physicalIndexEquiv hm j)=_
  dsimp only [f]
  rw [unpack_eval,unpack_eval]
  simp only [observedError,dite_eq_left i.isLt,cutW,rowWeight,cellSize,D]
  rw [←C]
  rfl

theorem exact_paired_durfee_cuts {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(k:ℕ)
    (x y:(b:PacketIndex m)→Fin (packetCount b)→ℕ)
    (g h:(b:PacketIndex m)→Fin (packetCount b)→ℝ):
    lowGap M (unpackPhysical hm x,unpackPhysical hm y) k-
        whiteGap (unpackPhysical hm g) (unpackPhysical hm h) k=
      (∑b:PacketIndex m,∑i∈range (packetCount b),rowWeight k (packetStart b) i*
        observedError (packetHeat M b) (packetHeat_pos mp b) (y b) (h b) i)-
      (∑b:PacketIndex m,∑i∈range (packetCount b),rowWeight k (packetStart b) i*
        observedError (packetHeat M b) (packetHeat_pos mp b) (x b) (g b) i):=by
  rw [pair_discrepancy mp,unpacked_packet_discrepancy,unpacked_packet_discrepancy]
#print axioms exact_paired_durfee_cuts
end KiwiLean.R007.BlockApprox
