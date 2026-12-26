import KiwiLean.R033.SpliceCentered
import KiwiLean.R033.PhysicalTerminalBudget
import KiwiLean.R033.PhysicalResampleRows

/-! Conditional price of both signed row maxima together with the actual
middle coefficients. The estimate is uniform over all large degrees and
is valid with both Gaussian signs retained at either end. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def physicalSpliceCost (F : FBM (1/2)) (n J : ℕ) (s : ℝ) (z : Fin 3 → DyadicWorld F) : ℝ :=
  spliceCost n J s (ordinaryPhysicalStream F (z 0)) (ordinaryPhysicalStream F (z 1))
    (ordinaryPhysicalStream F (z 2))

theorem physicalSpliceCost_eq (F : FBM (1/2)) (n J : ℕ) (s : ℝ) (z : Fin 3 → DyadicWorld F) :
    let h := terminalCut n
    physicalSpliceCost F n J s z =
      physicalResampleBill F s J (prefixCover h) (z 0) +
      physicalResampleBill F s J (prefixCover h) (z 1) +
      middleMark n (((h:ℝ)+1)^2) (ordinaryPhysicalStream F (z 2)) := by
  intro h
  simp only [physicalResampleBill,physicalRowRun_eq]
  rfl

theorem physicalSpliceCost_nonneg (F : FBM (1/2)) (n J : ℕ) (s : ℝ) (z : Fin 3 → DyadicWorld F) :
    0 ≤ physicalSpliceCost F n J s z := by
  rw [physicalSpliceCost_eq]
  exact add_nonneg (add_nonneg (physicalResampleBill_nonneg ..) (physicalResampleBill_nonneg ..))
    (div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (sqrt_nonneg _))

theorem physical_splice_cost (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (H0 : (∫ x, x ∂ν) = 0) (H2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ}, s^2=1 → ∀ {n : ℕ}, Even n → 4 ≤ n →
      ∀ J : ℕ, J ≤ prefixCover (terminalCut n) → ∀ η : ℝ,
      let h := terminalCut n
      let V := Measure.pi fun _ : Fin 3 => W
      let A := symmetricFourEvent F h 0 η
      Integrable (physicalSpliceCost F n J s) V ∧
        (∫ z in A, physicalSpliceCost F n J s z ∂V)/V.real A ≤
          2*C*((sqrt 2)⁻¹)^J + 3*(∫ x, |x| ∂ν)/((h:ℝ)+1) := by
  obtain ⟨C,cn,price⟩ := physical_resample_row_bill F
  refine ⟨C,cn,?_⟩
  intro s sg n hn n4 J jn η h V A
  let R : ℝ := (h:ℝ)+1
  let U := symmetricPhysicalEvent F h 0 η
  let S := Set.Icc (log 2) (log ((h:ℝ)+2))
  let k := fun t => 0 * exp (-η * min (t-log 2) (log ((h:ℝ)+2)-t))
  have ne : S.Nonempty := nonempty_Icc.mpr
    (log_le_log (by norm_num) (by simp))
  have band (x : ℝ) (hx : x ∈ S) : 2 ≤ exp x ∧ exp x ≤ (h:ℝ)+2 :=
    ⟨(log_le_iff_le_exp (by norm_num)).mp hx.1,(le_log_iff_exp_le (by positivity)).mp hx.2⟩
  have ck : Continuous k := by unfold k; fun_prop
  have pk (t : ℝ) (_ : t ∈ S) : 0 ≤ k t := by simp [k]
  let f := physicalResampleBill F s J (prefixCover h)
  let m := fun z => middleMark n (R^2) (ordinaryPhysicalStream F z)
  have hh : 2 ≤ h := by unfold h terminalCut; omega
  have rp : 0 < R := by unfold R; positivity
  have I := price W ν H H0 H2 raw ind noise sg h hh J jn S ne band k k ck ck pk pk
  obtain ⟨mm,mI,mE⟩ := physical_middle_mean W ν (ordinaryPhysicalStream F) raw H n (R^2)
  have z0 : 0 ≤ ∫ x, |x| ∂ν := integral_nonneg (fun _ => abs_nonneg _)
  let a := C*((sqrt 2)⁻¹)^J
  let b := 3*(∫ x, |x| ∂ν)/R
  have am : 0 ≤ a := by unfold a; positivity
  have bm : 0 ≤ b := div_nonneg (mul_nonneg (by norm_num) z0) rp.le
  have bound : (∫ x, m x ∂W) ≤ b := by
    rw [mE,Real.sqrt_sq rp.le]
    apply div_le_div_of_nonneg_right _ rp.le
    apply mul_le_mul_of_nonneg_right _ z0
    exact_mod_cast (show (middleSlots n).card≤3 by rcases middle_slots_size hn with c|c <;>omega)
  have Uₘ : MeasurableSet U := physical_signed_meas F h S ne ck ck
  have aggregate := three_observation_sum W f m I.1 mI (physicalResampleBill_meas ..) mm 0
  have stat := aggregate.2 U U Uₘ Uₘ le_rfl a b am bm I.2 I.2 bound
  have eq : physicalSpliceCost F n J s =
      (fun z : Fin 3 → DyadicWorld F => f (z 0)+f (z 1)+m (z 2)) :=
    funext (physicalSpliceCost_eq F n J s)
  have wall : A = endsEvent U U := by
    unfold A symmetricFourEvent
    rw [physical_wall_ends]
    rfl
  rw [wall,eq]
  constructor
  · simpa only [add_zero,one_mul] using aggregate.1
  simpa only [add_zero,one_mul,mul_one,a,mul_assoc,b,R] using stat

#print axioms physical_splice_cost
end KiwiLean.R033
