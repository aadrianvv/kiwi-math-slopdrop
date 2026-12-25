import KiwiLean.R007.OrdinaryWallLimit
import KiwiLean.R007.OrdinaryActualPositiveFloor

/-! Any common normalized limit is strictly positive in the physical
range of heat ratios. Test the zero threshold on one sequence of
temperatures and compare to the very same hard Gaussian prefactor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem ordinary_wall_limit_pos {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r : ℝ} (ar : 1/sqrt 2 < r) (r1 : r < 1) (br : packetGain < r)
    {a C θ c : ℝ} (cp : 0 < C)
    (hard : Tendsto (fun t => exp (a*t)*P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0})
      atTop (𝓝 C))
    (tp : 0 < θ) (tu : θ ≤ 1)
    (family : OrdinaryFamilyLimit (ordinaryNormalized a) θ c) : 0 < c := by
  obtain ⟨L,b,bp,floor⟩ := actual_gibbs_retained_continuous_floor J law ar r1 br
  choose B U hm hc he ht hsplit using coupled_continuous_reference law
  let M := fun n : ℕ => (n:ℝ)/θ
  have cap (n : ℕ) : (n:ℝ) ≤ M n := by
    exact (le_div_iff₀ tp).mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) tu)
  have heat : Tendsto (fun n : ℕ => (n:ℝ)/M n) atTop (𝓝 θ) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    unfold M
    field_simp
  have seq := family.tendsto (m := id) tendsto_id (Eventually.of_forall cap) heat
    (fun _ _ => 0) (Eventually.of_forall fun _ _ _ => by simp)
  have loglim : Tendsto (fun n : ℕ => log ((n:ℝ)+1)) atTop atTop :=
    ordinary_side_log_tendsto (m := id) tendsto_id
  apply lt_of_lt_of_le (mul_pos bp cp)
  apply le_of_tendsto_of_tendsto ((hard.comp loglim).const_mul b) seq
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (L*(2*L)),
    loglim.eventually_ge_atTop 0] with n hn large time
  let T := log ((n:ℝ)+1)
  have mp : 0 < M n := lt_of_lt_of_le (by exact_mod_cast hn) (cap n)
  have eq : P.real {z | ∀ q : ℚ, J (interior T (grid T q)) z ≤ 0} =
      P.real {z | ∀ t ∈ Icc 0 T, U T t z ≤ 0} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae_all_iff.mpr (fun q : ℚ => ht T (grid T q) (grid_mem time q))] with w ew
    apply propext
    exact (forall_congr' (fun q => by rw [ew q])).trans
      (grid_test time (Y := fun t => U T t w) ((hc T w).2))
  have fl := floor hn large mp (cap n) (U T) (fun t => (hm T t).2)
    (fun z => (hc T z).2) (ht T)
  change b*(exp (a*T)*P.real {z | ∀ q : ℚ, J (interior T (grid T q)) z ≤ 0}) ≤
    exp (a*T)*ordinaryFullMass n (M n) (fun _ => max 0 0)
  rw [eq,max_self,ordinary_mass_zero n mp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left fl (exp_pos _).le

#print axioms ordinary_wall_limit_pos
end KiwiLean.R007.Gaussian
