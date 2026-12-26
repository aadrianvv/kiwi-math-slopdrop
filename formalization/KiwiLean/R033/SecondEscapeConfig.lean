import KiwiLean.R033.SecondConfigPrice
import KiwiLean.R033.SecondWallPrice

/-! Inside each configuration, the deterministic drift is charged
before discarding the two positive-argument tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss

theorem second_one_config (L : PathLaw stationary)
    (cap : ∃ b : ℝ, b ≤ 1/4 ∧ HasRate L.samples L.μ b)
    (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {μ : ℝ} (mp : 0 ≤ μ) {r : ℝ} (rp : 0 < r) (ru : r < 1) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {p D : ℝ}, 0 ≤ D →
      ∀ {n : ℕ}, 2 ≤ terminalCut n → Even n →
      (∀ i, Measurable (escapeMark F n i) ∧ Integrable (fun z => escapeMark F n i z ^ 2) W) →
      let h := terminalCut n
      let v := escapeLevel h p
      let V := Measure.pi fun _ : Fin 3 => W
      let Z := V.real (secondPowerEvent F h p (secondCost μ*D))
      (∀ i : Fin 4, ∀ t ∈ escapeWindow h,
        sharpAdded univ (fun j => 3*v j) (tagCenter h) i t ≤ escapeCoat h p D t) →
      ∀ {s : ℝ}, (∀ k : ℕ, ((2:ℝ)^k)^(13/8-2*r) = (s^2)^k) →
      ∀ m : ℕ, ∀ u : KacTag h → Option (Fin m),
      V.real {z | physicalDriftWord F n μ z ∈ negativeDegree n ∧ escapeGrades F n p z = uncap u} ≤
        Z * ∏ i, levelWeight (transferSlotBudget K C (13/8) r (v i)
          (escapeMoment F W n i)) (s^2) (u i) := by
  obtain ⟨K,kp,pay⟩ := second_gaussian_price L cap F W ind noise
  obtain ⟨C,c1,post⟩ := escape_grades_price F W ind noise rp ru
  have cp := zero_lt_one.trans_le c1
  refine ⟨K,C,kp,cp,?_⟩
  intro p D dn n wh even int h v V Z mesh s powid m u
  let c := uncap u
  let k := secondGrades n μ p D c
  let A := escapeWall F h k
  let B := {z | escapeGrades F n p z = c}
  have vp (i) : 0 < v i := escapeLevel_pos ..
  have zp : 0 < Z := second_power_positive F W ind noise wh p
    (mul_nonneg (secondCost_pos mp).le dn)
  have R := post wh int k (secondGrades_cont n μ p D c) (secondGrades_nonneg mp dn n p c) p c
  have top := escape_weight_combine V zp kp.le cp.le (by norm_num : (0:ℝ) ≤ 13/8)
    powid vp (escapeMoment_nonneg F W n) u A B (pay wh mp dn mesh c) R
  apply le_trans _ top
  apply ENNReal.toReal_mono (measure_ne_top V _) (measure_mono_ae ?_)
  have full : ∀ᵐ z ∂V, ∀ i : Fin 3, ∀ j, fullPrimitiveMatch F (2^j) (z i j) :=
    ae_all_iff.mpr (fun i =>
      (measurePreserving_eval (fun _ : Fin 3 => W) i).quasiMeasurePreserving.ae good)
  filter_upwards [full] with z hz
  rintro ⟨pass,eq⟩
  refine ⟨?_,eq⟩
  intro i t ht
  apply (second_raw_wall F even mp hz pass i t ht).trans
  unfold k secondGrades secondBase
  rw [add_assoc]
  apply add_le_add le_rfl
  exact (dyad_configured_wall (originalTagMark F n z) v vp c (fun j => congrFun eq j)
    (tagCenter h) i t).trans (add_le_add (mesh i t ht) le_rfl)

theorem second_no_large (F : FBM.{0} (1/2)) {μ : ℝ} (mp : 0 ≤ μ)
    {n : ℕ} (wh : 2 ≤ terminalCut n) (even : Even n) {p D : ℝ} (dn : 0 ≤ D)
    (mesh : ∀ i : Fin 4, ∀ t ∈ escapeWindow (terminalCut n),
      sharpAdded univ (fun j => 3*escapeLevel (terminalCut n) p j) (tagCenter (terminalCut n)) i t ≤
      escapeCoat (terminalCut n) p D t)
    {z : Fin 3 → DyadicWorld F} (good : ∀ u : Fin 3, ∀ i, fullPrimitiveMatch F (2^i) (z u i))
    (pass : physicalDriftWord F n μ z ∈ negativeDegree n)
    (k : ℕ) (small : ¬hasLarge k (escapeGrades F n p z)) :
    z ∈ secondPowerEvent F (terminalCut n) p (secondCost μ*(2^k*D)) := by
  let h := terminalCut n
  let v := escapeLevel h p
  have control := no_large_controls_all v (originalTagMark F n z) (escapeLevel_pos h p) k small
  have top := second_raw_wall F even mp good pass
  apply secondBase_subset F mp wh
  · intro i t ht
    apply (mesh i t ht).trans
    unfold escapeCoat powerCoat
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left (escapeCoat_nonneg h p dn t)
      (one_le_pow₀ (by norm_num))
  intro i t ht
  apply (top i t ht).trans
  unfold secondBase
  apply add_le_add le_rfl
  have base := mul_le_mul_of_nonneg_left (mesh i t ht) (by positivity : 0 ≤ (2:ℝ)^k)
  unfold escapeCoat powerCoat
  rw [mul_div_assoc]
  apply le_trans _ base
  rw [sharpAdded,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (blockProfile_positive ..).le
  exact (mul_le_mul_of_nonneg_left (control j) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

#print axioms second_one_config
#print axioms second_no_large
end KiwiLean.R033
