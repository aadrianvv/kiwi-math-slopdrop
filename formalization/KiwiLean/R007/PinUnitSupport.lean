import KiwiLean.R007.PinRectangles
import KiwiLean.R007.UnitPatchGram
/-! One positive number works for every moving unit block in every length
T, including blocks next to either boundary. It is the mass of one fixed
unit-window event times that of one fixed exterior pin box. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
def unitHard (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) : Set Ω :=
  {w | ∀ q : ℚ, J (interior 1 (grid 1 q)) w ≤ -1}

include law in
theorem unitHard_pos : 0 < P.real (unitHard J) := by
  let a := exp (1/2)
  have h : 0 < P.real (freeGrid J 1 ∩ whiteBox J 1 a (a+1)) :=
    white_rectangle_positive law zero_lt_one (by linarith)
  have H := h.trans_le (pin_box_sandwich law zero_le_one a (a+1)).2
  have K := pos_of_mul_pos_left H ENNReal.toReal_nonneg
  apply K.trans_le (measureReal_mono ?_ (measure_ne_top P _))
  intro w hw q
  have hq := (grid_mem (t:=1) zero_le_one q).2
  have e : 1 ≤ a*exp (-(grid 1 q)/2) := by
    rw [show a*exp (-(grid 1 q)/2) = exp (1/2-(grid 1 q)/2) by
      dsimp [a];rw [← exp_add];congr 1;ring]
    exact one_le_exp_iff.mpr (by linarith)
  have z := hw q
  change _ ≤ -a*(exp (-(grid 1 q)/2)+exp (-(1-grid 1 q)/2)) at z
  exact z.trans (by nlinarith only [e,mul_nonneg (exp_pos (1/2)).le (exp_pos (-(1-grid 1 q)/2)).le])

omit [IsProbabilityMeasure P] in
private theorem patch_observation (l r x : ℝ) :
    ⇑(J (patchLoad l r x)) =ᵐ[P] fun w => J (interior 1 x) w +
      shrink l * exp (-x/2) * J beginNoise w + shrink r * exp (-(1-x)/2) * J (endNoise 1) w := by
  let A := J (interior 1 x)
  let B := J beginNoise
  let C := J (endNoise 1)
  let b := shrink l * exp (-x/2)
  let c := shrink r * exp (-(1-x)/2)
  rw [patchLoad,map_add,map_add,map_smul,map_smul]
  filter_upwards [Lp.coeFn_add (A+b • B) (c • C),Lp.coeFn_add A (b • B),
    Lp.coeFn_smul b B,Lp.coeFn_smul c C] with w h i j k
  change ((A + b • B)+ c • C) w = _
  rw [h];change (A+b • B) w+(c • C) w = _
  rw [i,k];change (A w+(b • B) w)+c*C w=_
  rw [j];rfl

include law in
theorem uniform_unit_support : ∃ p : ℝ, 0<p ∧ p≤1 ∧ ∀ {s T : ℝ}, 0≤s → s+1≤T →
    ∀ {ι : Type} [Countable ι] (x : ι → ℝ), (∀ i, x i∈Icc 0 1) →
    p ≤ P.real {w | ∀ i, J (interior T (s+x i)) w ≤ -1} := by
  let E := unitHard J ∩ whiteBox J 1 (-1) 0
  let A := {y : ℝ → ℝ | ∀ i : ℚ, y (grid 1 i) ≤ -1}
  let B := {y : Bool → ℝ | ∀ i, y i ∈ Icc (-1) 0}
  have ma : MeasurableSet A := by
    simp only [A,ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have mb : MeasurableSet B := by
    simp only [B,ofPred_forall];exact MeasurableSet.iInter fun i => (measurable_pi_apply _) measurableSet_Icc
  have H := congrArg ENNReal.toReal ((independent_endpoints law 1).measure_inter_preimage_eq_mul A B ma mb)
  rw [ENNReal.toReal_mul] at H
  change P.real E = P.real (unitHard J) * P.real (whiteBox J 1 (-1) 0) at H
  rw [white_box_mass law zero_le_one] at H
  have pos : 0 < P.real E := H.symm ▸ mul_pos (unitHard_pos law) (independentPinMass_pos (by norm_num : (-1:ℝ)<0))
  refine ⟨P.real E,pos,?_,?_⟩
  · simpa only [probReal_univ] using (measureReal_mono (subset_univ E) (measure_ne_top P _))
  intro s T hs hT ι _ x hx
  let u := fun i => interior T (s+x i)
  let v := fun i => patchLoad s (T-s-1) (x i)
  have eq := countable_barrier_eq (eval_process law u) (eval_process law v) (fun _ => eval_meas J _)
    (fun _ => eval_meas J _) (fun _ => eval_mean law _) (fun _ => eval_mean law _)
    (fun i j => (eval_cov law _ _).trans ((window_patch_gram hs hT (hx i) (hx j)).trans (eval_cov law _ _).symm)) (fun _ => (-1:ℝ))
  change P.real E ≤ (P {w | ∀ i, J (u i) w ≤ -1}).toReal
  rw [eq]
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  obtain ⟨_,U,_,cU,_,hU,_⟩ := coupled_continuous_reference law 1
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => hU _ (grid_mem zero_le_one q)),
    ae_all_iff.mpr (fun i => hU _ (hx i)),
    ae_all_iff.mpr (fun i => patch_observation (J:=J) s (T-s-1) (x i))] with w qeq ieq peq
  intro hw i
  have cuts : ∀ q : ℚ, U (grid 1 q) w + 1 ≤ 0 := by
    intro q;rw [← qeq q];linarith [(hw.1 q)]
  have all := (grid_test zero_le_one (Y:=fun y => U y w + 1) ((cU w).2.add continuous_const)).mp cuts
  have L : J beginNoise w ≤ 0 := (hw.2 false).2
  have R : J (endNoise 1) w ≤ 0 := (hw.2 true).2
  have hp (s y : ℝ) : 0 ≤ shrink s * exp y := mul_nonneg (sqrt_nonneg _) (exp_pos _).le
  change J (patchLoad s (T-s-1) (x i)) w ≤ -1
  rw [peq i,ieq i]
  linarith only [all _ (hx i),mul_nonpos_of_nonneg_of_nonpos (hp s (-(x i)/2)) L,
    mul_nonpos_of_nonneg_of_nonpos (hp (T-s-1) (-(1-x i)/2)) R]

#print axioms unitHard_pos
#print axioms uniform_unit_support
end KiwiLean.R007.Gaussian
