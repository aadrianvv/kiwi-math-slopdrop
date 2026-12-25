import KiwiLean.R007.OrdinaryPhysicalExperiment
/-! Global physical coefficient arrays for the fixed entrance/rotated exit
experiment meet the SAME two-ended packet estimate at every cell. The
first coefficient corrects the retained sheet and the second is paid on
its independent reserve. Includes the artificial early variance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier

def dyadicFloor (j:ℕ):ℕ:=2^(Nat.log 2 j)
def physicalSeedHeat (m:ℕ)(M:ℝ)(j:ℕ):ℝ:=
  if (dyadicFloor j)^2≤m then 1/(dyadicFloor j:ℝ) else (j:ℝ)/M
def physicalSeedGain (m j:ℕ):ℝ:=
  if (dyadicFloor j)^2≤m then 0 else (j:ℝ)/((m:ℝ)+1)
def hybridOwnCoeff (m:ℕ)(M:ℝ)(j:ℕ):ℝ:=cellSD (physicalSeedHeat m M j)*keepGain (physicalSeedGain m j)-1
def hybridReserveCoeff (m:ℕ)(M:ℝ)(j:ℕ):ℝ:=cellSD (physicalSeedHeat m M j)*physicalSeedGain m j

theorem dyadic_floor_cell {m:ℕ}(b:PacketIndex m)(i:Fin (packetCount b)):
    dyadicFloor (packetStart b+i.val)=packetStart b:=by
  change 2^Nat.log 2 (cellAddress ⟨b,i⟩)=2^b.val
  rw [cellAddress_log]

theorem physical_hybrid_coincide {m:ℕ}(M:ℝ)(b:PacketIndex m)(i:Fin (packetCount b)):
    physicalSeedHeat m M (packetStart b+i.val)=hybridHeat M b i.val ∧
    physicalSeedGain m (packetStart b+i.val)=hybridGain b i:=by
  simp only [physicalSeedHeat,physicalSeedGain,hybridHeat,hybridGain,stablePacket,packetHeat,dyadic_floor_cell,Nat.cast_add,and_self]

theorem hybrid_packet_amplitude {m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(b:PacketIndex m)
    (i:ℕ)(hi:i∈range (packetCount b)):
    let j:=packetStart b+i
    let B:=4*(packetStart b:ℝ)/m+4/sqrt (packetStart b:ℝ)
    abs (hybridOwnCoeff m M j)≤B ∧ abs (hybridReserveCoeff m M j)≤B:=by
  intro j B
  let v:Fin (packetCount b):=⟨i,mem_range.mp hi⟩
  have E:=physical_hybrid_coincide M b v
  have G:=hybrid_gain_bounds hm b v
  let L:=packetStart b
  have ol:0<(L:ℝ):=by exact_mod_cast (packet_limits hm b).1
  have one:1≤(L:ℝ):=by exact_mod_cast (packet_limits hm b).1
  have nm:0<(m:ℝ):=by exact_mod_cast hm
  have ij:(j:ℝ)≤2*L:=by
    obtain ⟨_,_,n,_⟩:=packet_limits hm b
    have I:=mem_range.mp hi
    exact_mod_cast (show j≤2*L by dsimp only [j,L];omega)
  have st:=thermal_rotate_cost (hybrid_heat_pos mp b i) (hybrid_heat_cap hm mp lim b (mem_range.mp hi)) G.1 G.2
  change abs (cellSD (physicalSeedHeat m M j)*keepGain (physicalSeedGain m j)-1)≤B ∧
    abs (cellSD (physicalSeedHeat m M j)*physicalSeedGain m j)≤B
  rw [E.1,E.2]
  apply And.intro (st.1.trans _) (st.2.trans _)
  all_goals
    by_cases q:stablePacket b
    · simp only [hybridHeat,hybridGain,ite_eq_left q,add_zero,mul_zero]
      have S:sqrt (L:ℝ)≤L:=(sqrt_le_left ol.le).mpr (by nlinarith only [mul_le_mul_of_nonneg_right one ol.le])
      have inv:=one_div_le_one_div_of_le (sqrt_pos.mpr ol) S
      change _ ≤ 4*(L:ℝ)/m+4/sqrt (L:ℝ)
      have A:0≤(L:ℝ)/(m:ℝ):=by positivity
      have B:0≤1/sqrt (L:ℝ):=by positivity
      change 1/(L:ℝ)≤1/sqrt (L:ℝ) at inv
      simp only [div_eq_mul_inv,one_mul] at A B inv ⊢
      linarith only [inv,A,B]
    · simp only [hybridHeat,hybridGain,ite_eq_right q]
      have div₀:=div_le_div_of_nonneg_left (Nat.cast_nonneg j) nm lim
      have div₁:=div_le_div_of_nonneg_left (Nat.cast_nonneg j) nm (by linarith: (m:ℝ)≤m+1)
      have bound:=div_le_div_of_nonneg_right ij nm.le
      have eq:(↑(packetStart b):ℝ)+↑v.val=j:=by simp [j,v]
      rw [eq]
      simp only [packetHeat,div_eq_mul_inv] at *
      change _ ≤4*(L:ℝ)/m+4/sqrt (L:ℝ)
      have X:0≤4/sqrt (L:ℝ):=by positivity
      simp only [div_eq_mul_inv] at X
      first | change (j:ℝ)*M⁻¹+j*((m:ℝ)+1)⁻¹≤_ | change 2*((j:ℝ)*((m:ℝ)+1)⁻¹)≤_
      linarith only [div₀,div₁,bound,X]

#print axioms hybrid_packet_amplitude
end KiwiLean.R007.BlockApprox
