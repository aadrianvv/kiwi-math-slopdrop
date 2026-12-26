import KiwiLean.R007.OrdinaryPermanentGrid
import KiwiLean.R007.OrdinaryActualTerminalMark
import KiwiLean.R007.OrdinaryCompactSoftPrice

/-! The terminal contrast under a fixed soft wall has a uniformly small
positive tail relative to the retained mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low KiwiLean.R007.Switch
open KiwiLean.R007.SideCLT
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

open KiwiLean.R007.BlockFourier.Temperature

theorem retained_positive_contrast {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r D ε : ℝ} (ar : 1/sqrt 2 < r) (r1 : r < 1) (br : packetGain < r)
    (hu : -log r ≤ 1/4) (dp : 0 ≤ D) (ep : 0 < ε) :
    ∃ X : ℝ, 0 < X ∧ ∀ {m : ℕ} (hm : 0 < m) {M : ℝ} (mp : 0 < M) (lim : (m:ℝ) ≤ M),
      let T := log ((m:ℝ)+1)
      let A := ordinarySoftWall J T D (-log r)
      let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
      let F := fun z => (permanentGibbsPair J hm mp lim z).swap
      1 ≤ T → Q.real {z | X < lastWingContrast m M (F z)} ≤ softMass P J T D (-log r) * ε := by
  have hp := neg_pos.mpr (log_neg ((by positivity : 0 < (1:ℝ)/sqrt 2).trans ar) r1)
  obtain ⟨C,c0,S⟩ := permanent_physical_grid J law le_rfl ar r1.le br 48 le_rfl
  obtain ⟨B,α,bp,_,H⟩ := retained_negative_terminal_price law hp hu
  let V := B*(1+(D+2))^α
  let w := 1+C/(ε/2)
  have w1 : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have wp := zero_lt_one.trans_le w1
  have small : C/w^48 ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm, ← div_le_iff₀ (half_pos ep)]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ w1 (by decide : 48 ≠ (0:ℕ)))
  have decay := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const V)
  rw [zero_mul] at decay
  obtain ⟨y,hy⟩ := (decay.eventually (gt_mem_nhds (half_pos ep))).exists
  let x := 1/2+y
  have tiny : exp (1/2-x)*V ≤ ε/2 := by rw [show 1/2-x = -y by unfold x; ring]; exact hy.le
  refine ⟨max 1 (x+physicalBillAmplitude r (3*w)), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro m hm M mp lim T A Q F time
  have E := S hm mp lim (grid T) (fun q => softProfile T D (-log r) (grid T q))
    time (grid_mem (zero_le_one.trans time)) (fun _ => mul_nonneg dp (exp_pos _).le) wp
  let L : Set Ω := {z | J (interior T T) z ≤ -x}
  have me : MeasurableSet L := measurableSet_le (eval_meas J _) measurable_const
  have pr : MeasurePreserving (fun z : PermanentSample Ω m => z.1.1.1) Q (P.restrict A) :=
    measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_fst)
  have cut : Q.real ((fun z : PermanentSample Ω m => z.1.1.1) ⁻¹' L) = P.real (A ∩ L) := by
    rw [global_packet_event pr L me,measureReal_restrict_apply me,inter_comm]
  have contained := last_wing_excursion (m:=m) (M:=M) (η:=-log r) (w:=physicalBillAmplitude r (3*w))
    (x:=x) F (fun t z => J (interior T t) z.1.1.1)
  have sub : {z | max 1 (x+physicalBillAmplitude r (3*w)) < lastWingContrast m M (F z)}
      ⊆ {z | x+physicalBillAmplitude r (3*w) < lastWingContrast m M (F z)} :=
    by intro z hz; simp only [mem_ofPred_eq, max_lt_iff] at hz ⊢; exact hz.2
  have G := H time (grid T) (grid_mem (zero_le_one.trans time)) dp x
  have Z : P.real {z | ∀ q : ℚ, J (interior T (grid T q)) z ≤ 0} ≤ P.real A :=
    measureReal_mono (fun _ hz q => (hz q).trans (mul_nonneg dp (exp_pos _).le))
  apply ((measureReal_mono (sub.trans contained) (measure_ne_top Q _)).trans
    (measureReal_union_le ..)).trans
  change _ ≤ P.real A * ε
  rw [show P.real A * ε = P.real A*(ε/2)+P.real A*(ε/2) by ring]
  refine add_le_add (E.trans ?_) (cut.le.trans (G.trans ?_))
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left small measureReal_nonneg
  · rw [← mul_assoc, mul_comm (P.real A)]
    exact mul_le_mul tiny Z measureReal_nonneg (half_pos ep).le

#print axioms retained_positive_contrast
end KiwiLean.R007.Gaussian
