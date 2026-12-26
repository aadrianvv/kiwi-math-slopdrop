import KiwiLean.R007.OriginalWingCutDecomposition
import KiwiLean.R007.SignedPhysicalWingGap
import KiwiLean.R007.ActualRareWingDecoder
import KiwiLean.R007.OrdinaryActualEscape
/-! Exact stochastic and algebraic sign binding. Swapping the two true
Gibbs wings is done *before* retaining the Gaussian sign event. Reading
the thermal difference vector now recovers the same log sheet at every k
without involving the independent sum channel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch
open scoped ENNReal NNReal Topology

theorem unpacked_exact_difference {m:ℕ}(hm:0<m)(v s:(b:PacketIndex m)→Fin (packetCount b)→ℝ)(k:ℕ):
    whiteGap (unpackPhysical hm (fun b=>wingSide false (mixedPair (v b,s b))))
       (unpackPhysical hm (fun b=>wingSide true (mixedPair (v b,s b)))) k=
       sqrt 2*(∑b:PacketIndex m,∑i:Fin (packetCount b),rowWeight k (packetStart b) i.val*v b i):=by
  let X:=unpackPhysical hm (fun b=>wingSide false (mixedPair (v b,s b)))
  let Y:=unpackPhysical hm (fun b=>wingSide true (mixedPair (v b,s b)))
  let f:=fun i:Fin m=>cutW k i.val*(Y i-X i)
  change ∑i:Fin m,f i=_
  rw [←(physicalIndexEquiv hm).sum_comp f,Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl;intro b _
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  let j:Σ b:PacketIndex m,Fin (packetCount b):=⟨b,i⟩
  have E:(physicalIndexEquiv hm j).val+1=packetStart b+i.val:=zeroCell_succ hm j
  have D:((physicalIndexEquiv hm j).val:ℝ)+1=((packetStart b+i.val:ℕ):ℝ):=by exact_mod_cast E
  change f (physicalIndexEquiv hm j)=_
  dsimp only [f,X,Y]
  rw [unpack_eval,unpack_eval]
  change cutW k (physicalIndexEquiv hm j).val * (rightWing (v b i,s b i)-leftWing (v b i,s b i))=_
  rw [decoded_signed_letter];simp only [cutW,rowWeight,D];ring

theorem actual_thermal_cells_ae {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(m:ℕ)(M:ℝ):
    ∀ᵐz ∂P,∀(b:PacketIndex m)(i:Fin (packetCount b)),
      J (logDyadicLoad (packetStart b) i.val (packetHeat M b)) z=
       cellSD (((packetStart b+i.val:ℕ):ℝ)/M)*J (logCell (packetStart b+i.val)) z:=by
  apply ae_all_iff.mpr;intro b;apply ae_all_iff.mpr;intro i
  simp only [logDyadicLoad,map_smul,packetHeat]
  exact Lp.coeFn_smul _ _

theorem swapped_original_readout {Ω:Type*}{m:ℕ}(M:ℝ)(F:Ω→ArrayPair m)(k:ℕ)(z:Ω):
    actualUnscaledSign M (fun x=>(F x).swap) k z=lowGap M (F z) k/2:=by
  unfold actualUnscaledSign KiwiLean.R007.BlockFourier.Temperature.rdgap lowGap
  simp only [Prod.snd_swap,Prod.fst_swap];ring

#print axioms unpacked_exact_difference
#print axioms actual_thermal_cells_ae
#print axioms swapped_original_readout
end KiwiLean.R007.BlockApprox
