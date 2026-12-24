import KiwiLean.R404.GateJointAperture
import KiwiLean.R404.GateSeparation

/-! The shell exponent one suffices for the error in transferring the
cut estimates to a nearby parameter. Its coefficient can be made
arbitrarily small by reducing the bias window after fixing the mesh. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter RectPivotal Pivotal ArmMenger KiwiLean.R398.Arm
open KiwiLean.R398 (flipColors)
open scoped Classical

private theorem phase_mirror (p : Icc (0:ℝ) 1) (z : Site) (s n : ℕ) :
    phaseCost p 2 z s n = phaseCost (unitInterval.symm p) 2 z s n := by
  have eq : flipColors ⁻¹' phaseEvent 2 z s n = phaseEvent 2 z s n := by
    ext ω
    change shellArms 2 (flipColors ω) z s n ↔ shellArms 2 ω z s n
    rw [split_shell_colors,split_shell_colors,flip_twice,and_comm]
  have pull := polarity_law ((finite_boxAround z n).subset inter_subset_left) (shell_reads 2 z s n) p
  rw [eq] at pull
  exact pull

theorem shell_drift {D : ℝ → Set Site} {B M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (env : CriticalEnvelope M H) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ (z : Site) (s n : ℕ), 4 ≤ s → 64*s ≤ n →
      ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → (1/2-(p:ℝ))*(n:ℝ)^(3/4:ℝ) ≤ b →
        phaseCost p 2 z s n ≤ phaseCost critical 2 z s n +
          ((1/2-(p:ℝ)) * (n:ℝ)^(3/4:ℝ)) * C * ((s:ℝ)/n) := by
  obtain ⟨a,K,ap,K1,control⟩ := positive_phase_window_from_critical_orders disks
    (critical_orders_from_literature papers) env
  obtain ⟨t,tp,tri⟩ := small_rank_three_aperture K1 env
  let T := tripleCoeff M H (annFourCost K)
  let C := max 1 (totalSiteBudget K T)
  refine ⟨min a t,C,lt_min ap tp,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro z s n sp wide p pc dose
  let Q : ShellQuery := ⟨z,2,s,n,Or.inl rfl,by omega,by omega⟩
  let q := unitInterval.symm p
  have eq : (q:ℝ)-(critical:ℝ) = 1/2-(p:ℝ) := by change 1-(p:ℝ)-1/2 = _; ring
  have cq : (critical:ℝ) ≤ q := by linarith
  have diff : (siteLaw q).real Q.event ≤ (siteLaw critical).real Q.event +
      ((q:ℝ)-(critical:ℝ)) * (C * (Q.scale * anchorWeight Q)) := by
    apply ordinary_growth_bound (finite_boxAround ..) Q.reader cq
    intro u hu
    have du : ((u:ℝ)-(critical:ℝ))*Q.scale ≤ min a t := by
      have lim : ((q:ℝ)-(critical:ℝ))*Q.scale ≤ min a t := by rw [eq]; exact dose
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hu.2.le _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans lim
    have lower : WeightedLowerQueries Q u K anchorWeight := by
      intro A rank v cv vu
      have le : A.outer ≤ Q.outer := le_of_not_gt (fun h => rank.not_ge (lower_outer_rank Q A h).le)
      have scale : A.scale ≤ Q.scale := Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr le) (by norm_num)
      exact control A v cv ((mul_le_mul (sub_le_sub_right vu _) scale
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sub_nonneg.mpr hu.1.le)).trans
          (du.trans (min_le_left _ _)))
    have three : ThreePrices Q u T := tri Q u hu.1.le (du.trans (min_le_right _ _)) lower
    exact (genuine_positive_site_sum K1 hu.1.le lower three wide).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) (anchorWeight_pos Q).le))
  have aw : anchorWeight Q = (s:ℝ)/n := by
    simp [Q,anchorWeight,phaseExponent,show ¬ s ≤ 3 by omega]
  rw [phase_mirror]
  rw [eq,aw] at diff
  exact diff.trans_eq (by change _ + _ * (C * ((n:ℝ)^(3/4:ℝ) * ((s:ℝ)/n))) =
    (siteLaw critical).real Q.event + _; ring)

#print axioms shell_drift
end KiwiLean.R404.Triangular.Nolin.Gates
