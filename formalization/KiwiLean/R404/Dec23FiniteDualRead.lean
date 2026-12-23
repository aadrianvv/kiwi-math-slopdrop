import KiwiLean.R404.Dec23FixedCellArmGate
/-! Honest joint measurability for finite nearcritical terminal reads and
critical cell measurements on the SAME independent site labels. No choice
or measurability of a random enumeration of components is presumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def dualSpinRead (D:Finset Site)(p:Icc (0:ℝ) 1)(v:ArmLabels):D→Bool×Bool:=
  fun z=>(shortcutThresholdConfig p v z,shortcutThresholdConfig critical v z)

theorem measurable_dualSpinRead (D:Finset Site)(p:Icc (0:ℝ) 1):Measurable (dualSpinRead D p):=by
  apply measurable_pi_lambda
  intro z
  exact ((measurable_pi_apply z.val).comp (measurePreserving_shortcutThresholdConfig p).measurable).prodMk
    ((measurable_pi_apply z.val).comp (measurePreserving_shortcutThresholdConfig critical).measurable)

theorem measurable_of_two_finite_spins {X:Type*} [MeasurableSpace X] (D:Finset Site)(p:Icc (0:ℝ) 1)(f:ArmLabels→X)
    (same:∀v w:ArmLabels,(∀z∈D,shortcutThresholdConfig p v z=shortcutThresholdConfig p w z)→
        (∀z∈D,shortcutThresholdConfig critical v z=shortcutThresholdConfig critical w z)→f v=f w):Measurable f:=by
  let A:=dualSpinRead D p
  let choose (d:D→Bool×Bool):ArmLabels:=if H:∃v,A v=d then H.choose else 0
  have E (v:ArmLabels):A (choose (A v))=A v:=by
    have H:∃w,A w=A v:=⟨v,rfl⟩
    change A (if H:∃w,A w=A v then H.choose else 0)=A v
    rw [dite_eq_left H];exact H.choose_spec
  have express:f=(fun d=>f (choose d))∘A:=by
    funext v
    apply same v (choose (A v))
    · intro z hz
      exact (congrArg Prod.fst (congrFun (E v) ⟨z,hz⟩)).symm
    · intro z hz
      exact (congrArg Prod.snd (congrFun (E v) ⟨z,hz⟩)).symm
  rw [express]
  exact (measurable_of_countable _).comp (measurable_dualSpinRead D p)

theorem thresholdBoard_eq_on_board (B:Set Site)(p:Icc (0:ℝ) 1){v w:ArmLabels}
    (read:∀z∈B,shortcutThresholdConfig p v z=shortcutThresholdConfig p w z):
    thresholdBoard B p v=thresholdBoard B p w:=by
  ext z
  change (shortcutThresholdConfig p v z=true ∧ z∈B) ↔ (shortcutThresholdConfig p w z=true ∧ z∈B)
  by_cases inside:z∈B
  · rw [read z inside]
  · simp [inside]

theorem fixed_gate_eq_of_spins (B:Set Site)(z:Site){v w:ArmLabels}
    (read:∀x∈B,shortcutThresholdConfig critical v x=shortcutThresholdConfig critical w x):
    firstRimGate B v z ↔ firstRimGate B w z:=by
  unfold firstRimGate
  rw [thresholdBoard_eq_on_board B critical read]

#print axioms measurable_of_two_finite_spins
#print axioms fixed_gate_eq_of_spins
end KiwiLean.R404.Triangular.RecordCross
end
