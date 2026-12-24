import KiwiLean.R007.MarkedFuture
import KiwiLean.R007.PinReadouts
import KiwiLean.P4a.WindowGrid
/-! Raw Borel end conditions for the two fixed soft cap windows, including
the two actual exterior state coordinates. They are expressed at the
interfaces of the hard middle; the l/r soft profiles are reflected. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal

def leftWindowTime (L : ℝ) (q : ℚ) : Iic (0:ℝ) := ⟨grid L q-L,by
  change min L (max 0 (q:ℝ))-L≤0
  exact sub_nonpos.mpr (min_le_left _ _)⟩

def leftSoftCap (L : ℝ) (hL : 0≤L) (D η e : ℝ) : Set (Prior State) :=
  {z | leftRead (z ⟨-L,neg_nonpos.mpr hL⟩)∈Icc 0 e ∧
    ∀ q : ℚ,readout (z (leftWindowTime L q))≤D*exp (-η*grid L q)}

def rightWindowTime (L : ℝ) : Unit ⊕ ℚ → ℝ := Sum.elim (fun _=>L) (grid L)

def rightSoftCap (L D η e : ℝ) : Set ((Unit ⊕ ℚ) → State) :=
  {z | rightRead (z (.inl ()))∈Icc 0 e ∧
    ∀ q : ℚ,readout (z (.inr q))≤D*exp (-η*(L-grid L q))}

theorem left_soft_cap_meas (L : ℝ) (hL : 0≤L) (D η e : ℝ) : MeasurableSet (leftSoftCap L hL D η e) := by
  let v : Iic (0:ℝ) := ⟨-L,neg_nonpos.mpr hL⟩
  have a : Measurable leftRead := by unfold leftRead;fun_prop
  have b : Measurable readout := measurable_pi_apply (0:Fin 2)
  exact ((a.comp (measurable_pi_apply v)) measurableSet_Icc).inter <| by
    change MeasurableSet {z : Prior State|∀ q : ℚ, readout (z (leftWindowTime L q))≤D*exp (-η*grid L q)}
    simp only [ofPred_forall];exact MeasurableSet.iInter fun q=>measurableSet_le (b.comp (measurable_pi_apply _)) measurable_const

theorem right_soft_cap_meas (L D η e : ℝ) : MeasurableSet (rightSoftCap L D η e) := by
  have a : Measurable rightRead := by unfold rightRead;fun_prop
  have b : Measurable readout := measurable_pi_apply (0:Fin 2)
  exact ((a.comp (measurable_pi_apply (.inl () : Unit ⊕ ℚ))) measurableSet_Icc).inter <| by
    change MeasurableSet {z : (Unit ⊕ ℚ) → State|∀ q : ℚ,readout (z (.inr q))≤D*exp (-η*(L-grid L q))}
    simp only [ofPred_forall];exact MeasurableSet.iInter fun q=>measurableSet_le (b.comp (measurable_pi_apply _)) measurable_const

theorem right_window_nonneg {L : ℝ} (hL : 0≤L) : ∀ i,0≤rightWindowTime L i
  | .inl _ => hL
  | .inr q => (grid_mem hL q).1

def twoSoftCaps {Ω : Type} (Z : ℝ → Ω → State) (L D η e S : ℝ) : Set Ω :=
  {w | (leftRead (Z (-L) w)∈Icc 0 e ∧ ∀ q : ℚ,readout (Z (grid L q-L) w)≤D*exp (-η*grid L q)) ∧
    (∀ q : ℚ,readout (Z (grid S q) w)≤0) ∧
    (rightRead (Z (S+L) w)∈Icc 0 e ∧ ∀ q : ℚ,readout (Z (S+grid L q) w)≤D*exp (-η*(L-grid L q)))}

theorem two_soft_caps_eq {Ω : Type} (Z : ℝ → Ω → State) (L : ℝ) (hL : 0≤L) (D η e S : ℝ) :
    ((prior Z 0 ⁻¹' leftSoftCap L hL D η e) ∩ window Z readout (grid S) 0) ∩
       afterMark Z (rightWindowTime L) S (rightSoftCap L D η e) = twoSoftCaps Z L D η e S := by
  ext w
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,leftSoftCap,rightSoftCap,twoSoftCaps,
    afterMark,window,prior,leftWindowTime,rightWindowTime,Sum.elim_inl,Sum.elim_inr,zero_add,and_assoc]
#print axioms two_soft_caps_eq
end KiwiLean.R007.Gaussian
