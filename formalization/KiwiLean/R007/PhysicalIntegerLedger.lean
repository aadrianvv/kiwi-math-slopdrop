import KiwiLean.R007.WholePhysicalReadout
import KiwiLean.R007.PhysicalArrayUnpacking
import KiwiLean.R007.GaussianCurveVariation
/-! An exact ledger for the signed white readout.  This holds on ONE
full-measure event for every integer cutoff, in particular both m and
m+1.  It equates the decoded step sum minus the continuous reference to
the sum of its explicit physical temperature and quadrature corrections. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier

theorem physical_packet_sum {E:Type*}[AddCommMonoid E]{m:ℕ}(hm:0<m)(f:ℕ→E):
    (∑j∈range m,f (j+1))=∑b:PacketIndex m,∑i:Fin (packetCount b),f (packetStart b+i.val):=by
  rw [←Fin.sum_univ_eq_sum_range]
  rw [←(physicalIndexEquiv hm).sum_comp (fun j:Fin m=>f (j.val+1)),Fintype.sum_sigma]
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro i _
  exact congrArg f (zeroCell_succ hm ⟨b,i⟩)

theorem true_capped_packet_sum {m:ℕ}(hm:0<m)(k:ℕ):
    physicalCellSum k m=∑b:PacketIndex m,∑i:Fin (packetCount b),
       trueCappedCell k (packetStart b+i.val) (by have p:=(packet_limits hm b).1;omega):=by
  let f : ℕ → Driving := fun i => if h : 0 < i then trueCappedCell k i h else 0
  calc physicalCellSum k m = ∑j∈range m,f (j+1) := by
         unfold physicalCellSum
         apply sum_congr rfl;intro i _
         simp only [f,dite_eq_left (Nat.succ_pos i)]
       _ = ∑b:PacketIndex m,∑i:Fin (packetCount b),f (packetStart b+i.val) := physical_packet_sum hm f
       _ = _ := by
         apply sum_congr rfl;intro b _
         apply sum_congr rfl;intro i _
         have H:0<packetStart b+i.val:=by have P:=(packet_limits hm b).1;omega
         simp only [f,dite_eq_left H]

theorem physical_normalized_integer_ledger {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P){m:ℕ}(hm:0<m)(σ:ℕ→ℝ):
    ∀ᵐw ∂P,∀k:ℕ,0<k→
     (∑b:PacketIndex m,∑i:Fin (packetCount b),rowWeight k (packetStart b) i.val*
       (σ (packetStart b+i.val)*J (unitCellLoad (packetStart b+i.val)) w))-
        sqrt (2*(k:ℝ))*J (physicalLoad (Real.log ((m:ℝ)+1)) (Real.log k)) w=
     (∑b:PacketIndex m,thresholdCurve (packetStart b) (fun i=>σ (packetStart b+i)-1)
        (fun i:Fin (packetCount b)=>J (unitCellLoad (packetStart b+i.val)) w) k)+
     (∑b:PacketIndex m,∑i:Fin (packetCount b),(rowWeight k (packetStart b) i.val*
         J (unitCellLoad (packetStart b+i.val)) w-
         J (trueCappedCell k (packetStart b+i.val) (by have p:=(packet_limits hm b).1;omega)) w)):=by
  apply ae_all_iff.mpr;intro k
  by_cases kp:0<k
  · let V:=fun (b:PacketIndex m)(i:Fin (packetCount b))=>
        J (trueCappedCell k (packetStart b+i.val) (by have p:=(packet_limits hm b).1;omega))
    have R:J (physicalLoad (log ((m:ℝ)+1)) (log k))=(1/sqrt (2*(k:ℝ))) •
        (∑b:PacketIndex m,∑i:Fin (packetCount b),V b i):=by
      simp only [physical_reference_is_cell_sum m k kp,true_capped_packet_sum hm k,map_smul,map_sum,V]
    rw [R]
    filter_upwards [Lp.coeFn_smul (1/sqrt (2*(k:ℝ))) (∑b:PacketIndex m,∑i:Fin (packetCount b),V b i),
      Lp.coeFn_finsetSum univ (fun b:PacketIndex m=>∑i:Fin (packetCount b),V b i),
      ae_all_iff.mpr (fun b:PacketIndex m=>Lp.coeFn_finsetSum univ (V b))] with w S A B
    intro _
    have C:(∑b:PacketIndex m,∑i:Fin (packetCount b),V b i) w=
        ∑b:PacketIndex m,∑i:Fin (packetCount b),V b i w:=by
      rw [A,Finset.sum_apply]
      apply sum_congr rfl;intro b _
      rw [B b,Finset.sum_apply]
    rw [S,Pi.smul_apply,smul_eq_mul,C,←mul_assoc,
      mul_one_div_cancel (show sqrt (2*(k:ℝ))≠0 by positivity),one_mul]
    simp only [thresholdCurve,linearCellTotal,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply sum_congr rfl;intro b _
    apply sum_congr rfl;intro i _
    dsimp only [V];ring
  · exact Eventually.of_forall (fun _ h=>False.elim (kp h))
#print axioms physical_normalized_integer_ledger
end KiwiLean.R007.Gaussian
