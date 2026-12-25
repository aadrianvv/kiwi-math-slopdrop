import KiwiLean.R007.OrdinaryExitMinimum
import KiwiLean.R007.OrdinaryPermanentExitStrip
import KiwiLean.R007.OrdinaryJointSignTransfer

/-! Lift the compact approximation on the two Gaussian channels back
to the permanent marked experiment. Other acceptance tests may already
depend on every coordinate of that experiment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal Topology ProbabilityTheory MeasureTheory

theorem ordinary_full_exit_packet {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (r : Bool) {m : ℕ} (hm : 0 < m)
    (M : ℝ) (k : ℕ) (z : Ω) :
    ordinaryFullExitRead J r m M k z =
      @packetStep m (ordinaryExitCoeff r m M) (fun i => J (logCell i) z) k / sqrt ((m : ℝ)+1) := by
  have E : Finset.Ico 1 (m+1) = Finset.Icc 1 m := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  rw [ordinaryFullExitRead,E,physical_packet_Icc hm]
  simp only [packetStep,rowWeight,ordinaryExitWeight,mul_assoc]

theorem ordinary_full_exit_permanent {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m : ℕ} (hm : 0 < m) (M : ℝ) (k : ℕ)
    (z : PermanentSample Ω m) :
    ordinaryFullExitPair J m M k z.1.1 = permanentNormalCut J M k z := by
  rw [ordinaryFullExitPair,ordinary_full_exit_packet J false hm,ordinary_full_exit_packet J true hm,
    ← add_div]
  rfl

theorem ordinary_full_minimum_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {a : ℝ} (au : a ≤ 1) {m : ℕ} (hm : 0 < m)
    (M : ℝ) (b : ℕ → ℝ) :
    Measurable (fun z => lateMinimum au m (fun k => ordinaryFullExitPair J m M k z) b) := by
  apply finite_min_meas
  intro k
  have E (r : Bool) : Measurable (ordinaryFullExitRead J r m M k) := by
    simp_rw [show ordinaryFullExitRead J r m M k = _ from funext (ordinary_full_exit_packet J r hm M k)]
    exact (ordinary_packet_eval_meas J m _ _).div_const _
  exact (((E false).comp measurable_fst).add ((E true).comp measurable_snd)).neg.sub_const _

theorem shifted_exit_minimum_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (a θ : ℝ) (p R m : ℕ) :
    Measurable (shiftedExitMinimum J a θ p R m) := by
  apply finite_min_meas (Finset.univ : Finset (Fin (p+1))) Finset.univ_nonempty
    (fun i z => -shiftedExitPairRead J R (exp (-(R : ℝ))) θ (ordinaryExitPoint a i) m z)
  intro i
  exact (((eval_meas J _).comp measurable_fst).add ((eval_meas J _).comp measurable_snd)).neg

def lateRankClamp (a : ℝ) (m k : ℕ) : ℕ := max ⌈a * ((m : ℝ)+1)⌉₊ k

theorem lateRankClamp_ge (a : ℝ) (m k : ℕ) :
    a * ((m : ℝ)+1) ≤ lateRankClamp a m k :=
  Nat.ceil_le.mp (le_max_left _ _)

theorem lateRankClamp_eq {a : ℝ} {m k : ℕ} (hk : k ∈ ordinaryLateRanks a m) :
    lateRankClamp a m k = k := max_eq_right (Finset.mem_Icc.mp hk).1

theorem ordinary_late_minimum_strip {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (A : Set Ω) {m : ℕ} (hm : 0 < m) {a M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M)
    (ap : 0 < a) (au : a ≤ 1) (big : 8 ≤ a * ((m : ℝ)+1)) (late : 4 < (m : ℝ)*(a/8)^2)
    (b : ℕ → ℝ) {δ : ℝ} (dp : 0 ≤ δ) :
    let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    Q.real {z : PermanentSample Ω m |
      |lateMinimum au m (fun k => ordinaryFullExitPair J m M k z.1.1) b| ≤ δ} ≤
      (2*δ/macroReserveFloor a)*P.real A := by
  intro Q
  have E := permanent_right_minimum_strip J law A hm mp lim ap au big late
    (ordinaryLateRanks a m) (ordinary_late_nonempty au m) (lateRankClamp a m)
    (lateRankClamp_ge a m) b dp
  have same (z : PermanentSample Ω m) :
      lateMinimum au m (fun k => ordinaryFullExitPair J m M k z.1.1) b =
        (ordinaryLateRanks a m).inf' (ordinary_late_nonempty au m)
          (fun k => -permanentNormalCut J M (lateRankClamp a m k) z - b k) := by
    apply Finset.inf'_congr (ordinary_late_nonempty au m) rfl
    intro k hk
    simp only [lateRankClamp_eq hk,ordinary_full_exit_permanent J hm M k z]
  simp_rw [same]
  exact E

#print axioms ordinary_late_minimum_strip
end KiwiLean.R007.Gaussian

namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox
open scoped ENNReal Topology ProbabilityTheory MeasureTheory

theorem scalar_sign_replacement {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X Y : Ω → ℝ) (B : Set Ω) {δ u v : ℝ} (dp : 0 ≤ δ)
    (cost : μ.real {z | δ < |Y z-X z|} ≤ u)
    (strip : μ.real {z | |Y z| ≤ δ} ≤ v) :
    |μ.real (B ∩ {z | 0 ≤ X z}) - μ.real (B ∩ {z | 0 ≤ Y z})| ≤ u+v := by
  have H := price_simultaneous_sign_replacement μ ({()} : Finset Unit)
    (Finset.singleton_nonempty ()) (fun _ => X) (fun _ => Y) B dp (u := u) (v := v)
    (by simpa [abs_sub_comm] using cost)
    (by simpa only [Finset.inf'_singleton] using strip)
  simpa using H

theorem permanent_late_sign_replacement {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (A : Set Ω) {m : ℕ} (hm : 0 < m) {a M : ℝ} (mp : 0 < M) (lim : (m : ℝ) ≤ M)
    (ap : 0 < a) (au : a ≤ 1) (big : 8 ≤ a * ((m : ℝ)+1)) (late : 4 < (m : ℝ)*(a/8)^2)
    (b : ℕ → ℝ) {δ η θ : ℝ} {p R : ℕ} (dp : 0 ≤ δ) (B : Set (PermanentSample Ω m))
    (cost : ((P.restrict A).prod P).real {z | δ <
        |lateMinimum au m (fun k => ordinaryFullExitPair J m M k z) b -
          shiftedExitMinimum J a θ p R m z|} ≤ P.real A * η) :
    let Q := (((P.restrict A).prod P).prod P).prod (permanentUniforms m)
    |Q.real (B ∩ {z | 0 ≤ shiftedExitMinimum J a θ p R m z.1.1}) -
      Q.real (B ∩ {z | ∀ k ∈ ordinaryLateRanks a m, 0 ≤ -permanentNormalCut J M k z - b k})| ≤
      P.real A * η + (2*δ/macroReserveFloor a)*P.real A := by
  intro Q
  let L := fun z : PermanentSample Ω m => z.1.1
  let U := shiftedExitMinimum J a θ p R m
  let V := fun z => lateMinimum au m (fun k => ordinaryFullExitPair J m M k z) b
  have lawL : MeasurePreserving L Q ((P.restrict A).prod P) :=
    measurePreserving_fst.comp measurePreserving_fst
  have me : MeasurableSet {z | δ < |V z - U z|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((ordinary_full_minimum_meas J au hm M b).sub (shifted_exit_minimum_meas J a θ p R m)))
  have eq : {z : PermanentSample Ω m |
      ∀ k ∈ ordinaryLateRanks a m, 0 ≤ -permanentNormalCut J M k z - b k} =
      {z | 0 ≤ V (L z)} := by
    ext z
    simp only [V,L,lateMinimum,Finset.le_inf'_iff,ordinary_full_exit_permanent J hm M]
  rw [eq]
  exact scalar_sign_replacement Q (U ∘ L) (V ∘ L) B dp
    ((lawL.measureReal_preimage me.nullMeasurableSet).trans_le cost)
    (ordinary_late_minimum_strip law A hm mp lim ap au big late b dp)

#print axioms permanent_late_sign_replacement
end KiwiLean.R007.Gaussian
