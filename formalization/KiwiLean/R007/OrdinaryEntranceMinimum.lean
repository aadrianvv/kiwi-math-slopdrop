import KiwiLean.R007.OrdinaryEntranceFresh
import KiwiLean.R007.OrdinaryMacroMinStrip

/-! One fresh letter translates every entrance cut by the same amount.
Consequently the boundary strip of the fixed left mark costs only one
exponential density, independently of the number of cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.BlockFourier.EndpointPacket
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem decoded_first_block {k : ℕ} (kp : 0 < k) (x y : Fin 1 → ℝ)
    (w v : unitInterval) :
    decodedBlock (L:=1) (n:=1) (by decide) (by decide) k ((x,y),(w,v)) =
      freshEntranceValue w - freshEntranceValue v := by
  simp [decodedBlock,entranceBlock,entranceCell,addr,entranceRaw,seedValues,wingSide,
    freshEntranceValue,min_eq_right (show 1 ≤ k from kp)]

theorem inserted_entrance_zero {j : ℕ} (u : EntranceUniform j) (v w : unitInterval) :
    insertEntranceUniform u v w 0 = (w,v) := by
  simp [insertEntranceUniform]

theorem inserted_entrance_succ {j : ℕ} (u : EntranceUniform j) (v w : unitInterval) (b : Fin j) :
    insertEntranceUniform u v w b.succ = u b := by
  simp [insertEntranceUniform]

abbrev EntranceSheets (j : ℕ) := (EntranceCellIndex j → ℝ) × (EntranceCellIndex j → ℝ)

theorem entrance_read_shift {j k : ℕ} (kp : 0 < k) (x : EntranceSheets (j+1))
    (u : EntranceUniform j) (v w : unitInterval) :
    entranceRead (j+1) k (x,insertEntranceUniform u v w) =
      entranceRead (j+1) k (x,insertEntranceUniform u v v) +
      (freshEntranceValue w - freshEntranceValue v) := by
  simp only [entranceRead,Fin.sum_univ_succ,inserted_entrance_zero,inserted_entrance_succ,
    Fin.val_zero,pow_zero,decoded_first_block kp]
  ring

def entranceMin (j : ℕ) {K : ℕ} (kp : 0 < K) (z : EntranceMark j) : ℝ :=
  (Finset.Icc 1 K).inf' ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,kp⟩⟩ (fun k => entranceRead j k z)

theorem entrance_min_measurable (j : ℕ) {K : ℕ} (kp : 0 < K) :
    Measurable (entranceMin j kp) :=
  finite_min_meas _ _ _ (entrance_read_measurable j)

theorem entrance_min_shift {j K : ℕ} (kp : 0 < K) (x : EntranceSheets (j+1))
    (u : EntranceUniform j) (v w : unitInterval) :
    entranceMin (j+1) kp (x,insertEntranceUniform u v w) =
      entranceMin (j+1) kp (x,insertEntranceUniform u v v) +
      (freshEntranceValue w - freshEntranceValue v) := by
  have ne : (Finset.Icc 1 K).Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,kp⟩⟩
  refine Eq.trans ?_ (finite_min_translate _ ne (fun k => entranceRead (j+1) k (x,insertEntranceUniform u v v)) _)
  apply Finset.inf'_congr ne rfl
  intro k hk
  exact entrance_read_shift (Finset.mem_Icc.mp hk).1 x u v w

theorem entrance_min_uniform_strip {j K : ℕ} (kp : 0 < K) (x : EntranceSheets (j+1))
    {δ : ℝ} (dp : 0 ≤ δ) :
    entranceUniforms (j+1) {u | |entranceMin (j+1) kp (x,u)| ≤ δ} ≤
      ENNReal.ofReal (2*δ) := by
  have E : Measurable (fun u => entranceMin (j+1) kp (x,u)) :=
    (entrance_min_measurable (j+1) kp).comp measurable_prodMk_left
  apply entrance_uniform_strip dp (measurableSet_le (continuous_abs.measurable.comp E) measurable_const)
  intro u v
  refine ⟨freshEntranceValue v - entranceMin (j+1) kp (x,insertEntranceUniform u v v),?_⟩
  intro w h
  change |entranceMin (j+1) kp (x,insertEntranceUniform u v w)| ≤ δ at h
  rw [entrance_min_shift] at h
  convert h using 2
  ring

#print axioms entrance_read_shift
#print axioms entrance_min_uniform_strip
end KiwiLean.R007.BlockApprox
