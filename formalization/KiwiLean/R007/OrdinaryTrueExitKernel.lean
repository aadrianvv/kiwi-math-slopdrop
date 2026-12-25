import KiwiLean.R007.OrdinaryHybridAmplitude
import KiwiLean.R007.CompactExitHeatMesh
/-! Bind the two continuum channels back to the *actual* rotated and
thermally decoded finite Gibbs experiment, on every retained physical
cell. Its quantitative cutoff precludes a drifting dyadic phase. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier

theorem macroscopic_packet_is_late {m:ℕ}(hm:0<m)(b:PacketIndex m)
    (i:Fin (packetCount b)){ε:ℝ}(ep:0<ε)
    (big:4<(m:ℝ)*ε^2)(inWindow:ε*((m:ℝ)+1)≤packetStart b+i.val):
    ¬stablePacket b:=by
  intro small
  have K:(packetStart b:ℝ)^2≤m:=by exact_mod_cast small
  have n:= (packet_limits hm b).2.2.1
  have H:i.val<packetStart b:=i.isLt.trans_le n
  have T:ε*(m:ℝ)≤2*packetStart b:=by
    linarith only [inWindow,ep,show (i.val:ℝ)≤packetStart b by exact_mod_cast H.le]
  have sqT:=pow_le_pow_left₀ (mul_nonneg ep.le (Nat.cast_nonneg _)) T 2
  have B:=mul_lt_mul_of_pos_right big (show 0<(m:ℝ) by exact_mod_cast hm)
  nlinarith only [K,sqT,B]

theorem actual_macroscopic_row_kernel {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(b:PacketIndex m)
    (i:Fin (packetCount b))(k:ℕ){ε:ℝ}(ep:0<ε)(big:4<(m:ℝ)*ε^2)
    (inWindow:ε*((m:ℝ)+1)≤packetStart b+i.val):
    let j:=packetStart b+i.val
    let N:ℝ:=(m:ℝ)+1
    let heat:=cellSD (physicalSeedHeat m M j)
    let gain:=physicalSeedGain m j
    let own:=rowWeight k (packetStart b) i.val*heat*keepGain gain
    let reserve:=rowWeight k (packetStart b) i.val*heat*gain
    (own=exitKernel false (N/M) (k/N) (j/N)) ∧
    (reserve=exitKernel true (N/M) (k/N) (j/N)):=by
  intro j N heat gain own reserve
  have np:0<N:=by dsimp only [N];positivity
  have L:0<packetStart b:=(packet_limits hm b).1
  have jp:0<(j:ℝ):=by exact_mod_cast (show 0<j by dsimp only [j];omega)
  have jm:j≤m:=((cellAddress_range hm (cellAddress ⟨b,i⟩)).mp ⟨⟨b,i⟩,rfl⟩).2
  have jM:(j:ℝ)≤M:=(show (j:ℝ)≤m by exact_mod_cast jm).trans lim
  have x0:0≤(k:ℝ)/N:=div_nonneg (Nat.cast_nonneg _) np.le
  have j1:(j:ℝ)/N≤1:=(div_le_one np).mpr (by dsimp only [N];linarith only [show (j:ℝ)≤m by exact_mod_cast jm])
  have z:=div_pos jp np
  have late:=macroscopic_packet_is_late hm b i ep big inWindow
  have H:(j:ℝ)/M/((j:ℝ)/N)=N/M:=by field_simp [jp.ne',np.ne',mp.ne']
  have W:(k:ℝ)/N/((j:ℝ)/N)=k/j:=by field_simp [jp.ne',np.ne']
  have pre:=physical_hybrid_coincide M b i
  have hheat:physicalSeedHeat m M j=j/M:=by rw [pre.1,hybridHeat,ite_eq_right late];rfl
  have hgain:physicalSeedGain m j=j/N:=by rw [pre.2,hybridGain,ite_eq_right late];simp only [j,N,Nat.cast_add]
  have K(r:Bool):=compact_exit_exact_letter (div_pos jp mp) ((div_le_one mp).mpr jM) z j1 x0 r
  change _ ∧ _
  dsimp only [own,reserve,heat,gain]
  rw [hheat,hgain,←H, K false,K true,W]
  constructor <;> rfl

#print axioms actual_macroscopic_row_kernel
end KiwiLean.R007.BlockApprox
