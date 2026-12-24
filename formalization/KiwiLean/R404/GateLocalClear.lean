import KiwiLean.R404.GateCentralLower
import KiwiLean.R404.GateShellDrift
import KiwiLean.R404.Dec23NolinSingleHexLower

/-! The separation argument in the small physical window. Choose the
mesh before shrinking the parameter range. This allows exponent one
in the variable-inner-radius error term. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter Clock RectPivotal Pivotal ArmMenger KiwiLean.R398.Arm
open scoped Classical Topology

private theorem inner_cap {D : ℝ → Set Site} {B M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (env : CriticalEnvelope M H) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ r : ℕ, 8 ≤ r → ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 →
      (1/2-(p:ℝ))*(r:ℝ)^(3/4:ℝ) ≤ b →
        (siteLaw p).real (alternating (diskExit r)) * (r:ℝ)^(5/4:ℝ) ≤ C := by
  obtain ⟨b,K,bp,K1,law⟩ := full_phase_window_from_critical_orders disks
    (critical_orders_from_literature papers) env
  have Kp := zero_lt_one.trans_le (annFourCost_ge K1)
  refine ⟨b,annFourCost K * (4:ℝ)^(5/4:ℝ),bp,by positivity,?_⟩
  intro r rp p pc near
  have dose : |(p:ℝ)-(critical:ℝ)| * (2*((r:ℝ)/2))^(3/4:ℝ) ≤ b := by
    change |(p:ℝ)-1/2| * _ ≤ _
    rw [abs_of_neg (sub_neg.mpr pc),neg_sub,show 2*((r:ℝ)/2) = r by ring]
    exact near
  have inc : alternating (diskExit r) ⊆ {ω | FourBox ω 0 (r/2-1)} := by
    apply Subset.trans _ (alternating_in_box _)
    apply Subset.trans _ (single_disk_subset_alternating_word (by omega))
    apply alternating_mono
    exact fun _ hx => (show 2*((r/2:ℕ):ℝ) ≤ (r:ℝ) by exact_mod_cast (show 2*(r/2)≤r by omega)).trans hx
  have size : ((r/2-1:ℕ):ℝ) ≤ 2*((r:ℝ)/2) := by
    rw [show 2*((r:ℝ)/2) = r by ring]
    exact_mod_cast (show r/2-1 ≤ r by omega)
  have pay := shell_four_power law K1 dose 0 (r/2-1) (by omega) size
  have pos : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have scale : (r:ℝ)/4 ≤ ((r/2-1:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    exact_mod_cast (show r ≤ (r/2-1)*4 by omega)
  apply (mul_le_mul_of_nonneg_right (((measureReal_mono inc).trans pay).trans
    (mul_le_mul_of_nonneg_left (negative_power_of_div_le pos (by norm_num)
      (by norm_num) scale) Kp.le)) (by positivity)).trans_eq
  rw [mul_assoc,mul_assoc,← Real.rpow_add pos,neg_add_cancel,Real.rpow_zero,mul_one]

private theorem mesh_four {D : ℝ → Set Site} {B M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (env : CriticalEnvelope M H) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 64 ≤ n → ∃ b : ℝ, 0 < b ∧ ∀ r s : ℕ, 4 ≤ s → s*n ≤ r →
      ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → (1/2-(p:ℝ))*(r:ℝ)^(3/4:ℝ) ≤ b →
      ∀ L : Finset Site, L.card ≤ 644*n →
      (∑ z ∈ L, phaseCost p 2 z s r) ≤ K * (n:ℝ)^(-(1/8:ℝ)) := by
  obtain ⟨K,K1,power⟩ := critical_four_on_cut disks papers
  obtain ⟨a,C,ap,Cp,drift⟩ := shell_drift disks papers env
  have Kp := zero_lt_one.trans_le K1
  refine ⟨644*(K+1),by positivity,?_⟩
  intro n np
  let f := 1/(n:ℝ)
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have fp : 0 < f := by unfold f; positivity
  refine ⟨min a (f^(1/8:ℝ)/C),lt_min ap (by positivity),?_⟩
  intro r s sp sn p pc small L card
  have wide := (Nat.mul_le_mul_left s np).trans sn
  rw [mul_comm s 64] at wide
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have ratio : (s:ℝ)/r ≤ f := (div_le_div_iff₀ rp pos).mpr (by rw [one_mul]; exact_mod_cast sn)
  have pay (z : Site) : phaseCost p 2 z s r ≤ (K+1) * f^(9/8:ℝ) := by
    apply (drift z s r sp wide p pc (small.trans (min_le_left _ _))).trans
    rw [add_mul,one_mul]
    apply add_le_add
    · exact (power z s r (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ratio (by norm_num)) Kp.le)
    apply (mul_le_mul ((le_div_iff₀ Cp).mp (small.trans (min_le_right _ _))) ratio
      (by positivity) (by positivity)).trans_eq
    rw [←Real.rpow_add_one fp.ne']
    norm_num
  apply (Finset.sum_le_sum (fun z _ => pay z)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have size : (L.card:ℝ) ≤ 644*(n:ℝ) := by exact_mod_cast card
  apply (mul_le_mul_of_nonneg_right size (by positivity)).trans_eq
  unfold f
  rw [one_div,Real.inv_rpow pos.le,← Real.rpow_neg pos.le,
    show -(1/8:ℝ) = 1 + -(9/8:ℝ) by norm_num,Real.rpow_add pos,Real.rpow_one]
  ring

theorem local_clear {D : ℝ → Set Site} {B d M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (env : CriticalEnvelope M H) :
    ∃ n : ℕ, 64 ≤ n ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop,
      ∀ s : ℕ, 4 ≤ s → s*n ≤ r → ∀ p : Icc (0:ℝ) 1, (p:ℝ)<1/2 →
      (1/2-(p:ℝ))*(r:ℝ)^(3/4:ℝ) ≤ b → ∀ L : Finset Site, L.card ≤ 644*n →
        (∀ z ∈ L, 6*r ≤ latticeDist 0 z) →
        a ≤ (siteLaw p).real (clear r s L) * (r:ℝ)^(5/4:ℝ) := by
  obtain ⟨a,b,ap,bp,law⟩ := local_threads disks papers dp sharp env
  obtain ⟨e,C,ep,Cp,high⟩ := inner_cap disks papers env
  obtain ⟨K,Kp,ready⟩ := mesh_four disks papers env
  have small : Tendsto (fun n : ℕ => C*K * (n:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using!
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp
        tendsto_natCast_atTop_atTop).const_mul (C*K))
  have half : 0 < a/2 := by positivity
  obtain ⟨n,scale,np⟩ := ((small.eventually (eventually_lt_nhds half)).and
    (eventually_ge_atTop 64)).exists
  obtain ⟨t,tp,pay⟩ := ready n np
  refine ⟨n,np,a/2,min b (min e t),half,lt_min bp (lt_min ep tp),?_⟩
  filter_upwards [law,eventually_ge_atTop 8] with r price rp s sp sn p pc dose L size far
  have lower := price p pc (dose.trans (min_le_left _ _))
  have cap := dose.trans (min_le_right _ _)
  have upper := high r rp p pc (cap.trans (min_le_left _ _))
  have cost := pay r s sp sn p pc (cap.trans (min_le_right _ _)) L size
  have sum0 : 0 ≤ ∑ z ∈ L, phaseCost p 2 z s r :=
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have combined := mul_le_mul upper cost sum0 Cp.le
  have cut := mul_le_mul_of_nonneg_right (clear_bound p r s (by omega) L far)
    (Real.rpow_nonneg (Nat.cast_nonneg r) (5/4:ℝ))
  linarith only [combined,lower,scale,cut]

#print axioms local_clear
end KiwiLean.R404.Triangular.Nolin.Gates
