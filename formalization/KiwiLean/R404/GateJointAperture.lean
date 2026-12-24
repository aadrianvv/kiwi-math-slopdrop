import KiwiLean.R404.GateJointEstimate
import KiwiLean.R404.Dec23TwoSignArmPhases
import KiwiLean.R404.Dec23CriticalPaperLimits

/-! Simultaneous annular and rectangular estimates in a small bias
window. All the intermediate parameters needed for the central
pivotal bound are covered by the same choice of constants. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter RectPivotal Pivotal ArmMenger KiwiLean.R398.Arm
open scoped Classical

def shellUpper (b L : ℝ) : Prop :=
  ∀ Q : ShellQuery, ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)| * Q.scale ≤ b →
    (siteLaw p).real Q.event ≤ L * anchorWeight Q

theorem annular_upper {b L : ℝ} (control : shellUpper b L) (L1 : 1 ≤ L)
    {n : ℕ} {p : Icc (0:ℝ) 1} (dose : |(p:ℝ)-(critical:ℝ)| * (n:ℝ)^(3/4:ℝ) ≤ b) :
    annularUpper p n L := by
  intro s sp sn
  let Q : ShellQuery := ⟨hub n,2,s,n,Or.inl rfl,sp,sn⟩
  apply (control Q p dose).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans L1)
  have np := sp.trans sn
  have pos : 0 < (s:ℝ)/(n:ℝ) := by positivity
  have le : (s:ℝ)/(n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast sn)
  have exp : (1:ℝ) ≤ phaseExponent 2 s := by unfold phaseExponent; split_ifs <;> norm_num
  exact (Real.rpow_le_rpow_of_exponent_ge pos le exp).trans_eq (Real.rpow_one _)

theorem shell_four_power {b L : ℝ} (control : shellUpper b L) (L1 : 1 ≤ L)
    {r : ℝ} {p : Icc (0:ℝ) 1} (dose : |(p:ℝ)-(critical:ℝ)| * (2*r)^(3/4:ℝ) ≤ b) :
    FourPower p r (annFourCost L) := by
  intro x t t1 size
  by_cases small : t = 1
  · subst t
    simpa only [Nat.cast_one,Real.one_rpow,mul_one] using
      (show (siteLaw p).real {ω | FourBox ω x 1} ≤ 1 from measureReal_le_one).trans
        (annFourCost_ge L1)
  have t2 : 2 ≤ t := by omega
  let Q : ShellQuery := ⟨x,2,2,t,Or.inl rfl,by decide,t2⟩
  have d : |(p:ℝ)-(critical:ℝ)| * Q.scale ≤ b :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) size
      (by norm_num)) (abs_nonneg _)).trans dose
  have inc : {ω | FourBox ω x t} ⊆ Q.event := fun _ h => point_to_annular_four t2 h
  apply ((measureReal_mono inc).trans (control Q p d)).trans_eq
  change L * (((2:ℕ):ℝ)/t)^(phaseExponent 2 2) = _
  rw [show phaseExponent 2 2 = (5/4:ℝ) by norm_num [phaseExponent],
    Real.div_rpow (by positivity) (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _),annFourCost]
  push_cast
  ring

theorem rect_and_annulus {D : ℝ → Set Site} {B M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (env : CriticalEnvelope M H) :
    ∃ b K L : ℝ, 0 < b ∧ 1 ≤ K ∧ 1 ≤ L ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : Icc (0:ℝ) 1,
      (p:ℝ) < 1/2 → (1/2-(p:ℝ)) * (n:ℝ)^(3/4:ℝ) ≤ b →
      ∀ q : Icc (0:ℝ) 1, (q:ℝ) ∈ Ioo (p:ℝ) (1/2:ℝ) →
        RectArmPower q (4*n) K ∧ annularUpper q n L := by
  obtain ⟨a,L,ap,L1,control⟩ := full_phase_window_from_critical_orders disks
    (critical_orders_from_literature papers) env
  let F := annFourCost L
  let K := tripleCoeff M H F
  let A := max 1 (pivotalSumConstant (completeCoeff M H K))
  let b := min (min a (1/4:ℝ)) A⁻¹
  have A1 : 1 ≤ A := le_max_left _ _
  have Ap := zero_lt_one.trans_le A1
  have bp : 0 < b := lt_min (lt_min ap (by norm_num)) (inv_pos.mpr Ap)
  have F1 : 1 ≤ F := annFourCost_ge L1
  have K1 : 1 ≤ K := F1.trans (tripleCoeff_ge F1 M H)
  refine ⟨b / (4:ℝ)^(3/4:ℝ),K,L,div_pos bp (by positivity),K1,L1,?_⟩
  intro n np p pc small q hq
  let δ := |(p:ℝ)-(critical:ℝ)|
  have eq : δ = 1/2-(p:ℝ) := by change |(p:ℝ)-1/2| = _; rw [abs_of_neg (sub_neg.mpr pc),neg_sub]
  have d0 : 0 ≤ δ := abs_nonneg _
  have dose : δ * (4*(n:ℝ))^(3/4:ℝ) ≤ b := by
    rw [eq,Real.mul_rpow (by norm_num : (0:ℝ)≤4) (Nat.cast_nonneg _),mul_comm ((4:ℝ)^(3/4:ℝ)),
      ← mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp small
  have dose' : δ * (2*(n:ℝ))^(3/4:ℝ) ≤ b :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num)) d0).trans dose
  have ba : b ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have span : paramSpan p = Ioo (p:ℝ) (1/2:ℝ) := by
    change Ioo (min (1/2) (p:ℝ)) (max (1/2) (p:ℝ)) = _
    rw [min_eq_right pc.le,max_eq_left pc.le]
  have close (v : Icc (0:ℝ) 1) (hv : (v:ℝ) ∈ Ioo (p:ℝ) (1/2:ℝ)) :
      |(v:ℝ)-(critical:ℝ)| ≤ δ := by
    change |(v:ℝ)-1/2| ≤ δ
    rw [abs_of_neg (sub_neg.mpr hv.2),eq]
    linarith [hv.1]
  have ready : FourReady p (2*n) F M H := by
    refine ⟨?_,?_,?_⟩
    · have high : 1 ≤ (4*(n:ℝ))^(3/4:ℝ) := Real.one_le_rpow
        (by exact_mod_cast (show 1 ≤ 4*n by omega)) (by norm_num)
      exact ((le_mul_of_one_le_right d0 high).trans dose).trans
        ((min_le_left _ _).trans (min_le_right _ _))
    · have scale : δ * (A * (2*(n:ℝ))^(3/4:ℝ)) ≤ 1 := by
        rw [mul_comm A,← mul_assoc]
        exact ((mul_le_mul_of_nonneg_right (dose'.trans (min_le_right _ _)) Ap.le).trans_eq
          (inv_mul_cancel₀ Ap.ne'))
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) d0).trans scale
    intro v hv
    rw [span] at hv
    apply shell_four_power control L1
    rw [show (2:ℝ)*(2*n) = 4*n by ring]
    exact (mul_le_mul_of_nonneg_right (close v hv) (by positivity)).trans (dose.trans ba)
  refine ⟨ready.rectangle env F1 (q:=p) le_rfl (by rwa [span])
    (by push_cast; exact le_of_eq (by ring)),annular_upper control L1 ?_⟩
  exact (mul_le_mul (close q hq) (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num))
      (by positivity) d0).trans (dose.trans ba)

#print axioms rect_and_annulus
end KiwiLean.R404.Triangular.Nolin.Gates
