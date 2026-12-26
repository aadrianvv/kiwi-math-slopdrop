import KiwiLean.R007.OrdinaryTrueEntranceTailPrice
import KiwiLean.R007.OriginalWingCutDecomposition
import KiwiLean.R007.ExactTemperatureCuts

/-! Exact projection of the original finite integer comparisons onto the
initial dyadic packets. The relative error applies jointly to all the
entrance cuts, with no external independence hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.EndpointPacket
open KiwiLean.R007.BlockFourier.Temperature KiwiLean.R007.Switch
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem packed_rdgap {m : ℕ} (hm : 0 < m) (k : ℕ)
    (x : (b : PacketIndex m) → ArrayPair (packetCount b)) :
    rdgap k (unpackPhysical hm (fun b => (x b).1),unpackPhysical hm (fun b => (x b).2)) =
      ∑ b : PacketIndex m, rawPart (packetStart b) k (x b) := by
  let X := unpackPhysical hm (fun b => (x b).1)
  let Y := unpackPhysical hm (fun b => (x b).2)
  let f := fun i : Fin m => (min k (i.val+1) : ℕ) * ((Y i : ℝ) - X i)
  have E : rdgap k (X,Y) = ∑ i, f i := by
    simp only [rdgap,cappedMass,f,Nat.cast_sum,Nat.cast_mul,mul_sub,sum_sub_distrib]
  rw [E,← (physicalIndexEquiv hm).sum_comp f,Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun i _ => ?_
  dsimp only [f,X,Y,addr]
  have D : (physicalIndexEquiv hm ⟨b,i⟩).val+1 = packetStart b+i.val := zeroCell_succ hm ⟨b,i⟩
  rw [unpack_eval,unpack_eval,D]

theorem packet_split (m j : ℕ) (f : PacketIndex m → ℝ) :
    (∑ b, f b) = (∑ b : PacketIndex m with b.val < j, f b) +
      ∑ i, f (tailAddress m j i) := by
  rw [← sum_filter_add_sum_filter_not univ (fun b : PacketIndex m => b.val < j) f]
  congr 1
  symm
  refine sum_bij (fun i _ => tailAddress m j i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    simp [tailAddress]
  · intro i _ k _ e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  · intro b hb
    have le : j ≤ b.val := not_lt.mp (mem_filter.mp hb).2
    exact ⟨⟨b.val-j,by have := b.isLt; omega⟩,mem_univ _,Fin.ext (Nat.add_sub_of_le le)⟩

def entrancePacketGap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M)
    (lim : (m : ℝ) ≤ M) (j k : ℕ) (z : PermanentSample Ω m) : ℝ :=
  -(∑ b : PacketIndex m with b.val < j,
    rawPart (packetStart b) k (permanentPacket J hm mp lim b z)) / M

theorem entrance_packet_identity {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M)
    (lim : (m : ℝ) ≤ M) (j k : ℕ) (z : PermanentSample Ω m) :
    rdgap k (permanentGibbsPair J hm mp lim z).swap / M - entrancePacketGap J hm mp lim j k z =
      -permanentSuffixRaw J hm mp lim j k z / M := by
  have E : rdgap k (permanentGibbsPair J hm mp lim z).swap =
      -rdgap k (permanentGibbsPair J hm mp lim z) := neg_sub _ _ |>.symm
  have D : rdgap k (permanentGibbsPair J hm mp lim z) =
      ∑ b, rawPart (packetStart b) k (permanentPacket J hm mp lim b z) :=
    packed_rdgap hm k (fun b => permanentPacket J hm mp lim b z)
  rw [E,D,packet_split m j]
  unfold entrancePacketGap permanentSuffixRaw
  ring

theorem true_entrance_projection_price {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M)
      {T : ℝ} {ι : Type} [Countable ι] (t h : ι → ℝ),
      1 ≤ T → Real.log ((m : ℝ)+1) ≤ T → (∀ i, t i ∈ Set.Icc 0 T) → (∀ i, 0 ≤ h i) →
      ∀ K j : ℕ, 0 < K → K ≤ 2^j → ∀ {δ : ℝ}, 0 < δ →
      let A := {z : Ω | ∀ i, J (interior T (t i)) z ≤ h i}
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      Q.real {z | ∃ k : ℕ, 0 < k ∧ k ≤ K ∧
        δ < |rdgap k (F z) / M - entrancePacketGap J hm mp lim j k z|} ≤
        P.real A * (C * K / δ) * entranceTailQ^j := by
  obtain ⟨C,hC,S⟩ := true_entrance_suffix_price law
  refine ⟨C,hC,?_⟩
  intro m hm M mp lim T ι _ t h time len times levels K j kp kj δ dp A Q F
  simp only [F,entrance_packet_identity,abs_div,abs_of_pos mp,abs_neg]
  exact S hm mp lim t h time len times levels K j kp kj dp

#print axioms entrance_packet_identity
#print axioms true_entrance_projection_price
end KiwiLean.R007.BlockApprox
