import KiwiLean.R007.OrdinaryEntranceBlockRead

/-! A single finite left-cap experiment works at every sufficiently
large horizon. Its inputs are the main sheet and the sum sheet on the
same left loads, and the same fixed number of independent uniform pairs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.EndpointPacket
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

abbrev EntranceCellIndex (j : ℕ) := Σ b : Fin j, Fin (2^b.val)
abbrev EntranceMark (j : ℕ) :=
  ((EntranceCellIndex j → ℝ) × (EntranceCellIndex j → ℝ)) × (Fin j → unitInterval × unitInterval)

def entranceLoad (j : ℕ) (i : EntranceCellIndex j) : Driving :=
  logDyadicLoad (2^i.1.val) i.2.val (fixedSeedHeat (2^i.1.val))

theorem entrance_load_supported {j : ℕ} {R : ℝ} (width : log ((2:ℝ)^j) ≤ R)
    (i : EntranceCellIndex j) : sheetSupported (Ioc 0 R) (entranceLoad j i) := by
  refine entrance_raw_cap_supported (L:=2^i.1.val) (by positivity) ?_ i.2
  apply le_trans _ width
  apply Real.log_le_log (by positivity)
  have E : 2^i.1.val + 2^i.1.val ≤ (2:ℕ)^j := by
    rw [← Nat.mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) i.1.isLt
  exact_mod_cast E

def entranceRead (j k : ℕ) (u : EntranceMark j) : ℝ :=
  ∑ b : Fin j, decodedBlock (L:=2^b.val) (n:=2^b.val) (by positivity) (by positivity) k
    (((fun i => u.1.1 ⟨b,i⟩),(fun i => u.1.2 ⟨b,i⟩)),u.2 b)

theorem entrance_read_measurable (j k : ℕ) : Measurable (entranceRead j k) := by
  unfold entranceRead
  apply Finset.measurable_fun_sum
  intro b _
  have E := decoded_block_measurable (L:=2^b.val) (n:=2^b.val) (by positivity) (by positivity) k
  exact E.comp ((Measurable.of_eval (fun i => (measurable_pi_apply (⟨b,i⟩ : EntranceCellIndex j)).comp
    (measurable_fst.comp measurable_fst)) |>.prodMk (Measurable.of_eval (fun i =>
      (measurable_pi_apply (⟨b,i⟩ : EntranceCellIndex j)).comp (measurable_snd.comp measurable_fst)))).prodMk
        ((measurable_pi_apply b).comp measurable_snd))

def entranceIndex {m j : ℕ} (big : (2^j)^2 ≤ m) : Fin j ↪ PacketIndex m where
  toFun b := ⟨b.val,by
    have e : 2^j ≤ m := le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) big
    exact b.isLt.trans_le (Nat.le_succ_of_le (Nat.le_log_of_pow_le (by decide) e))⟩
  inj' _ _ eq := Fin.ext (congrArg (fun x : PacketIndex m => x.val) eq)

theorem entrance_index_stable {m j : ℕ} (big : (2^j)^2 ≤ m) (b : Fin j) :
    stablePacket (entranceIndex big b) :=
  (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) b.isLt.le) _).trans big

def entranceData {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m j : ℕ} (big : (2^j)^2 ≤ m)
    (z : PermanentSample Ω m) : EntranceMark j :=
  ((sheetRead J (entranceLoad j) z.1.1.1,sheetRead J (entranceLoad j) z.1.2),
    fun b => z.2 (entranceIndex big b))

theorem entrance_index_sum {m j : ℕ} (big : (2^j)^2 ≤ m) (f : PacketIndex m → ℝ) :
    (∑ b : PacketIndex m with b.val < j, f b) = ∑ i, f (entranceIndex big i) := by
  symm
  refine sum_bij (fun i _ => entranceIndex big i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  · exact fun _ _ _ _ eq => (entranceIndex big).injective eq
  · intro b hb
    exact ⟨⟨b.val,(mem_filter.mp hb).2⟩,mem_univ _,Fin.ext rfl⟩

theorem entrance_fixed_cap_price {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M)
    (lim : (m : ℝ) ≤ M) {j : ℕ} (big : (2^j)^2 ≤ m) (k : ℕ) (z : PermanentSample Ω m) :
    |entrancePacketGap J hm mp lim j k z - entranceRead j k (entranceData J big z)| ≤
      (∑ b : Fin j, (2:ℝ)^b.val) * (k / M) := by
  rw [entrancePacketGap,entrance_index_sum big,← sum_neg_distrib,sum_div,entranceRead,
    ← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun b _ => ?_
  have E := entrance_read_block_price J hm mp lim (entranceIndex big b) (entrance_index_stable big b) k z
  have H : (packetStart (entranceIndex big b) : ℝ) = (2:ℝ)^b.val := by
    change ((2^b.val : ℕ) : ℝ) = _
    simp
  exact E.trans_eq (congrArg (fun x : ℝ => x * (k / M)) H)

#print axioms entrance_load_supported
#print axioms entrance_read_measurable
#print axioms entrance_fixed_cap_price
end KiwiLean.R007.BlockApprox
