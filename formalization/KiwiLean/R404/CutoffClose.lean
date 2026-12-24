import KiwiLean.R404.CutoffLimit
import KiwiLean.R404.CutoffCollisions

/-! # Close retained activations are rare at every fixed cutoff

An observation region with O(R²) sites pays O(η^(3/4)) for two
distinct activated important sites within lattice distance ηR. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal Real
open scoped ENNReal Topology

def fire (R : ℝ) : Bias := activatedBias (rate R) 1 (rate_nonneg R) zero_le_one

theorem fire_bound : ∀ᶠ R : ℝ in atTop, (fire R:ℝ) ≤ 4/R^(3/4:ℝ) := by
  filter_upwards [fine_rate,eventually_gt_atTop (0:ℝ)] with R h rp
  apply (le_div_iff₀ (by positivity)).mpr
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h.1
  change 1-Real.exp (-(rate R*1)) ≤ _
  linarith only [Real.add_one_le_exp (-(rate R*1))]

def badPair (F : Finset Site) (R e η : ℝ) :=
  markFrame (fire R) ⁻¹' collision F ⌊η*R⌋₊ (microRadius e R)

theorem close_cost {K : ℝ} (k1 : 1 ≤ K) (frozen : FrozenOrder K)
    {e η : ℝ} (ep : 0 < e) (hp : 0 < η) (tiny : η < e/8) {C : ℝ} (cp : 0 < C) :
    ∀ᶠ R : ℝ in atTop, ∀ F : Finset Site, (F.card:ℝ) ≤ C*R^2 →
      markLaw.real (badPair F R e η) ≤
        C*16*collisionCost K*(e/2)^(-(5/4:ℝ))*η^(3/4:ℝ) := by
  filter_upwards [fire_bound,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/η),
    eventually_ge_atTop (2/e)] with R firele rp low high
  intro F count
  let r := ⌊η*R⌋₊
  let t := microRadius e R
  have r1 : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one,mul_comm];exact (div_le_iff₀ hp).mp low)
  have ul : (r:ℝ) ≤ η*R := Nat.floor_le (by positivity)
  have tl : e/2*R ≤ t := by
    have big : 2 ≤ e*R := by rw [mul_comm];exact (div_le_iff₀ ep).mp high
    have b : e*R < (t:ℝ)+1 :=
      (Nat.lt_floor_add_one (e*R)).trans_le
        (add_le_add_left (Nat.cast_le.mpr (le_max_right 1 _)) _)
    linarith only [big,b]
  have rt : 4*r < t := by
    have a := mul_lt_mul_of_pos_right tiny rp
    exact_mod_cast (show 4*(r:ℝ)<t by linarith only [a,ul,tl])
  have cost := collisionCost_pos k1
  have ft : 0 ≤ (fire R:ℝ) := (fire R).property.1
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  unfold badPair
  rw [← map_measureReal_apply (frame_preserving (fire R)).measurable (measurable_collision ..),
    (frame_preserving (fire R)).map_eq]
  apply (collision_bound k1 frozen F r1 rt (fire R)).trans
  calc
    _ ≤ C*R^2 * (4/R^(3/4:ℝ))^2 * collisionCost K *
        (e/2*R)^(-(5/4:ℝ)) * (η*R)^(3/4:ℝ) := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul count (pow_le_pow_left₀ ft firele _) (sq_nonneg _) (by positivity)) cost.le)
          (rpow_le_rpow_of_nonpos (by positivity) tl (by norm_num)) (by positivity) (by positivity))
        (rpow_le_rpow (by positivity) ul (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      have prod : R^(3/4:ℝ)*R^(5/4:ℝ) = R^2 := by rw [←rpow_add rp]; norm_num
      rw [mul_rpow (by positivity : 0 ≤ e/2) rp.le,mul_rpow hp.le rp.le,
        rpow_neg rp.le,← prod]
      field_simp
      ring

theorem close_rare {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e C : ℝ} (ep : 0 < e) (cp : 0 < C) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ F : Finset Site,
      (F.card:ℝ) ≤ C*R^2 → markLaw.real (badPair F R e η) ≤ δ := by
  obtain ⟨K,k1,bound⟩ := frozen_order dp order
  let L := C*16*collisionCost K*(e/2)^(-(5/4:ℝ))
  have small : Tendsto (fun η : ℝ => L*η^(3/4:ℝ)) (𝓝[>]0) (𝓝 0) := by
    have cont : ContinuousAt (fun η : ℝ => L*η^(3/4:ℝ)) 0 := by fun_prop (disch:=norm_num)
    simpa [Real.zero_rpow (by norm_num : (3/4:ℝ)≠0)] using
      cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,small.eventually_lt_const pos,
    (eventually_lt_nhds (show (0:ℝ) < e/8 by positivity)).filter_mono nhdsWithin_le_nhds]
    with η hp tiny size
  exact (close_cost k1 bound ep hp size cp).mono fun _ ok F h => (ok F h).trans tiny.le

#print axioms close_rare
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
