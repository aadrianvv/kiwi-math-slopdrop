import KiwiLean.R033.EscapeTriple
import KiwiLean.R033.EscapeWeight
import KiwiLean.R033.WindowPositiveBridge
import KiwiLean.R033.PhysicalShellLaw

/-! A true polynomial sample in a specified configuration is charged
once. Both signs and both reciprocal charts use the same tags. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss

theorem escape_coat_positive (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ} (wh : 2 ≤ h) (p : ℝ) {D : ℝ} (dn : 0 ≤ D) :
    0 < (Measure.pi (fun _ : Fin 3 => W)).real (escapeWall F h (fun _ => escapeCoat h p D)) := by
  obtain ⟨Q,wall⟩ := physical_common_wall_law F W ind noise h
  have pos := physical_window_mass_pos (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast (show 2 < h+2 by omega) : 2 < (h:ℝ)+2) Q
    (escapeWindow h) (escapeWindow_band h) (escapeCoat h p D)
    (fun t _ => escapeCoat_nonneg h p dn t)
  exact (pow_pos pos 4).trans_eq (wall _ (escapeWindow_nonempty h)
    (escapeCoat h p D) (powerCoat_cont ..)).2.symm

theorem escape_one_config (L : PathLaw stationary)
    (cap : ∃ b : ℝ, b ≤ 1/4 ∧ HasRate L.samples L.μ b)
    (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {r : ℝ} (rp : 0 < r) (ru : r < 1) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {p D : ℝ}, 0 ≤ D →
      ∀ {n : ℕ}, 2 ≤ terminalCut n → Even n →
      (∀ i, Measurable (escapeMark F n i) ∧ Integrable (fun z => escapeMark F n i z ^ 2) W) →
      let h := terminalCut n
      let v := escapeLevel h p
      let V := Measure.pi fun _ : Fin 3 => W
      let Z := V.real (escapeWall F h (fun _ => escapeCoat h p D))
      (∀ i : Fin 4, ∀ t ∈ escapeWindow h,
        sharpAdded univ (fun j => 3*v j) (tagCenter h) i t ≤ escapeCoat h p D t) →
      ∀ {s : ℝ}, (∀ k : ℕ, ((2:ℝ)^k)^(13/8-2*r) = (s^2)^k) →
      ∀ m : ℕ, ∀ u : KacTag h → Option (Fin m),
      V.real {z | physicalTerminalWord F n z ∈ negativeDegree n ∧ escapeGrades F n p z = uncap u} ≤
        Z * ∏ i, levelWeight (transferSlotBudget K C (13/8) r (v i)
          (escapeMoment F W n i)) (s^2) (u i) := by
  obtain ⟨K,kp,pay⟩ := escape_gaussian_price L cap F W ind noise
  obtain ⟨C,c1,post⟩ := escape_grades_price F W ind noise rp ru
  have cp := zero_lt_one.trans_le c1
  refine ⟨K,C,kp,cp,?_⟩
  intro p D dn n wh even int h v V Z mesh s powid m u
  let c := uncap u
  let f := escapeCoat h p D
  let k := gradeWall f v c
  let A := escapeWall F h k
  let B := {z | escapeGrades F n p z = c}
  have vp (i) : 0 < v i := escapeLevel_pos ..
  have cf : Continuous f := powerCoat_cont ..
  have fp (t : ℝ) (_ : t ∈ escapeWindow h) : 0 ≤ f t := escapeCoat_nonneg h p dn t
  have zp : 0 < Z := escape_coat_positive F W ind noise wh p dn
  have R := post wh int k (gradeWall_cont cf v c) (gradeWall_nonneg fp vp c) p c
  have top := escape_weight_combine V zp kp.le cp.le (by norm_num : (0:ℝ) ≤ 13/8)
    powid vp (escapeMoment_nonneg F W n) u A B (pay wh f cf fp v vp c) R
  apply le_trans _ top
  apply ENNReal.toReal_mono (measure_ne_top V _) (measure_mono_ae ?_)
  have full : ∀ᵐ z ∂V, ∀ i : Fin 3, ∀ j, fullPrimitiveMatch F (2^j) (z i j) :=
    ae_all_iff.mpr (fun i =>
      (measurePreserving_eval (fun _ : Fin 3 => W) i).quasiMeasurePreserving.ae good)
  filter_upwards [full] with z hz
  rintro ⟨pass,eq⟩
  refine ⟨?_,eq⟩
  have raw := true_four_config_barrier F even z hz (fun x => (pass.2 x).le)
    v vp c (fun i => congrFun eq i) (fun _ => escapeWindow h)
  intro i t ht
  exact (raw i t ht).trans (add_le_add_left (mesh i t ht) _)

#print axioms escape_one_config
end KiwiLean.R033
