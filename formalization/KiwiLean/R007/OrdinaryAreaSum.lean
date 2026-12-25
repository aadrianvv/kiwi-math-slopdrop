import KiwiLean.R007.OrdinaryMacroReplacement
import KiwiLean.R007.OrdinaryPermanentExitMinimum
import KiwiLean.R007.ExactSixRealMarks

/-! The sum of both centered areas in the permanent experiment has its
own Gaussian sheet. The first, retained sheet and its independent reserve
cancel before any independence or limiting argument is used. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockFourier.MacroBridge
open KiwiLean.R007.Switch
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

def wingTotal {m : ℕ} (M : ℝ) (mp : 0 < M) (v : ArrayPair m) : ℝ :=
  centeredWingMark M mp v.1 + centeredWingMark M mp v.2

def sumRead {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (m : ℕ) (M : ℝ) (z : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, cellSD (physicalSeedHeat m M i) * J (logCell i) z

theorem terminal_discrepancy {m : ℕ} {M : ℝ} (mp : 0 < M) (x : Fin m → ℕ) (g : Fin m → ℝ) :
    discrepancy mp 0 x g m = centeredWingMark M mp x * sqrt M - ∑ i, g i := by
  have E (i : Fin m) : cutW m i.val = 1 :=
    min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast i.isLt))
  have C : blockCharge 1 x = arrayMass x :=
    sum_congr rfl fun i _ => by rw [Nat.add_comm]
  have sp := sqrt_pos.mpr mp
  rw [centeredWingMark, ← C, ← charge_center]
  simp only [discrepancy, Nat.zero_add, E, one_mul, sum_sub_distrib, centeredStatistic,
    cellSize, rawRates, Nat.cast_one]
  congr 1
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ sp.ne']
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem decoded_sum_letter (v s : ℝ) : leftWing (v,s) + rightWing (v,s) = sqrt 2 * s := by
  change (s-v) / sqrt 2 + (s+v) / sqrt 2 = _
  rw [← add_div]
  apply (div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))).2
  rw [show sqrt 2 * s * sqrt 2 = (sqrt 2)^2 * s by ring, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem unpacked_exact_sum {m : ℕ} (hm : 0 < m)
    (v s : (b : PacketIndex m) → Fin (packetCount b) → ℝ) :
    (∑ i, unpackPhysical hm (fun b => wingSide false (mixedPair (v b,s b))) i) +
      (∑ i, unpackPhysical hm (fun b => wingSide true (mixedPair (v b,s b))) i) =
      sqrt 2 * ∑ b : PacketIndex m, ∑ i, s b i := by
  rw [← (physicalIndexEquiv hm).sum_comp (unpackPhysical hm
      (fun b => wingSide false (mixedPair (v b,s b)))),
      ← (physicalIndexEquiv hm).sum_comp (unpackPhysical hm
      (fun b => wingSide true (mixedPair (v b,s b)))),
      ← sum_add_distrib, Fintype.sum_sigma, mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [unpack_eval, unpack_eval]
  exact decoded_sum_letter (v b i) (s b i)

theorem permanent_white_sum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m : ℕ} (hm : 0 < m)
    (M : ℝ) (A : Set Ω) :
    let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    ∀ᵐ z ∂Q, (∑ i, unpackPhysical hm (permanentWingInput J M false z) i) +
      (∑ i, unpackPhysical hm (permanentWingInput J M true z) i) = sqrt 2 * sumRead J m M z.1.2 := by
  intro Q
  have cells : ∀ᵐ z : PermanentSample Ω m ∂Q,
      ∀ (b : PacketIndex m) (i : Fin (packetCount b)),
        J (logDyadicLoad (packetStart b) i.val (hybridHeat M b)) z.1.2 =
          cellSD (hybridHeat M b i.val) * J (logCell (packetStart b + i.val)) z.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae (permanent_cells_ae J m M))
  filter_upwards [cells] with z eq
  let W := fun (w : Ω) (b : PacketIndex m) (i : Fin (packetCount b)) =>
    J (logDyadicLoad (packetStart b) i.val (hybridHeat M b)) w
  let v := fun (b : PacketIndex m) (i : Fin (packetCount b)) =>
    keepGain (hybridGain b i) * W z.1.1.1 b i + hybridGain b i * W z.1.1.2 b i
  apply (unpacked_exact_sum hm v (W z.1.2)).trans
  rw [sumRead, physical_packet_Icc hm]
  apply congrArg (sqrt 2 * ·)
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  rw [(physical_hybrid_coincide M b i).1]
  exact eq b i

#print axioms terminal_discrepancy
#print axioms permanent_white_sum
end KiwiLean.R007.BlockApprox
