import KiwiLean.R007.OrdinaryEntranceCapRead
import KiwiLean.R007.OrdinaryTrueEntrancePrice

/-! Anti-concentration at the entrance comes from the first fresh positive
letter only. Condition first on the other uniforms. This argument remains
valid for any fixed values of the two left sheets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.R007.FreshSeed
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def freshEntranceValue (u : unitInterval) : ℝ := max (freshExpVector 1 u 0) 0

theorem fresh_entrance_strip {δ : ℝ} (dp : 0 ≤ δ) (a : ℝ) :
    (volume : Measure unitInterval) {u | |freshEntranceValue u - a| ≤ δ} ≤
      ENNReal.ofReal (2*δ) := by
  let f := fun u => freshExpVector 1 u 0
  have H : MeasurePreserving f volume unitExp :=
    (measurePreserving_eval (fun _ : Fin 1 => unitExp) 0).comp (fresh_exp_vector_law 1)
  let B := {x : ℝ | |max x 0 - a| ≤ δ}
  have mb : MeasurableSet B := measurableSet_le
    (continuous_abs.measurable.comp ((measurable_id'.max measurable_const).sub measurable_const)) measurable_const
  have E : B =ᵐ[unitExp] Icc (a-δ) (a+δ) := by
    filter_upwards [unitExp_nonnegative] with x hx
    apply propext
    change |max x 0 - a| ≤ δ ↔ a-δ ≤ x ∧ x ≤ a+δ
    rw [max_eq_left hx,abs_le]
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith only [l,r]
  have F (x : ℝ) : unitExp.real (Ici x) = exp (-max x 0) :=
    (congrArg ENNReal.toReal (exp_seed_survival x)).trans (ENNReal.toReal_ofReal (exp_pos _).le)
  change volume (f ⁻¹' B) ≤ _
  rw [H.measure_preimage mb.nullMeasurableSet,measure_congr (E.trans Ico_ae_eq_Icc.symm),
    ← Ici_sdiff_Ici,← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [measureReal_sdiff (Set.Ici_subset_Ici.mpr (by linarith only [dp])) measurableSet_Ici,F,F]
  exact ((le_abs_self _).trans (entrance_weight_lipschitz _ _)).trans_eq
    (by rw [abs_of_nonpos (by linarith only [dp])]; ring)

abbrev EntranceUniform (j : ℕ) := Fin j → unitInterval × unitInterval
def entranceUniforms (j : ℕ) : Measure (EntranceUniform j) :=
  Measure.pi fun _ => (volume : Measure unitInterval).prod volume
instance entrance_uniform_probability (j : ℕ) : IsProbabilityMeasure (entranceUniforms j) := by
  unfold entranceUniforms
  infer_instance

def insertEntranceUniform {j : ℕ} (u : EntranceUniform j) (v w : unitInterval) :
    EntranceUniform (j+1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => unitInterval × unitInterval) 0).symm ((w,v),u)

theorem entrance_uniform_strip {j : ℕ} {δ : ℝ} (dp : 0 ≤ δ)
    {B : Set (EntranceUniform (j+1))} (mb : MeasurableSet B)
    (bound : ∀ u v, ∃ a : ℝ, ∀ w, insertEntranceUniform u v w ∈ B → |freshEntranceValue w - a| ≤ δ) :
    entranceUniforms (j+1) B ≤ ENNReal.ofReal (2*δ) := by
  let U : Measure unitInterval := volume
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => unitInterval × unitInterval) 0).symm
  have H : MeasurePreserving e ((U.prod U).prod (entranceUniforms j)) (entranceUniforms (j+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) => U.prod U) 0).symm
  rw [← H.measure_preimage mb.nullMeasurableSet,Measure.prod_apply_symm (e.measurable mb)]
  apply (lintegral_mono (g:=fun _ => ENNReal.ofReal (2*δ)) ?_).trans_eq (by simp)
  intro u
  have mu : MeasurableSet ((fun x => (x,u)) ⁻¹' (e ⁻¹' B)) :=
    measurable_prodMk_right (e.measurable mb)
  dsimp only
  rw [Measure.prod_apply_symm mu]
  apply (lintegral_mono (g:=fun _ => ENNReal.ofReal (2*δ)) ?_).trans_eq (by simp [U])
  intro v
  obtain ⟨a,ha⟩ := bound u v
  apply le_trans _ (fresh_entrance_strip dp a)
  exact measure_mono (fun w h => ha w h)

#print axioms fresh_entrance_strip
#print axioms entrance_uniform_strip
end KiwiLean.R007.BlockApprox
