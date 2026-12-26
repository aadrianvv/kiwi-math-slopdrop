import KiwiLean.R033.PhysicalTerminalMixing
import KiwiLean.R033.RawPrefixObservables
import KiwiLean.R033.ConditionalStreamLaw

/-! Any measurable decision on a finite coefficient prefix is a valid
initial mark, including equalities and discrete sign decisions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem initial_prefix_mark (F : FBM.{0} (1/2)) {m : ℕ} {S : Set (Fin m → ℝ)}
    (ms : MeasurableSet S) :
    InitialMark F (prefixCover m) ((seqPrefix m ∘ ordinaryPhysicalStream F) ⁻¹' S) := by
  let ix := {i : Fin (prefixCover m) // ¬ prefixCover m ≤ i.val}
  let Z := fun (z : DyadicWorld F) (i : ix) => rawRowObs F i.val.val (z i.val.val)
  have read : seqPrefix m ∘ ordinaryPhysicalStream F = rowSiteRead (le_refl m) ∘ Z :=
    funext fun z => (rowSiteRead_actual F (le_refl m) z).symm
  rw [read,preimage_comp]
  constructor
  · have meas : Measurable Z :=
      Measurable.of_eval (fun i => (rawRowObs_meas F i.val.val).comp (measurable_pi_apply _))
    exact meas (rowSiteRead_meas _ ms)
  · intro x y he
    have eq : Z x = Z y := by
      funext i
      unfold Z
      rw [he i.val.val i.val.isLt]
    exact iff_of_eq (congrArg (· ∈ rowSiteRead (le_refl m) ⁻¹' S) eq)

#print axioms initial_prefix_mark
end KiwiLean.R033
