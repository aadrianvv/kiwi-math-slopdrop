import KiwiLean.S0003.BallProfile
import KiwiLean.S0003.FirstVariation
import KiwiLean.S0003.DemboConstant

/-! Applying the polar variation estimate to an actual cluster
of equal balls. Distances are expressed in the microscopic unit
r/u of the vacancy calculation, so the common radius is u − ζ. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Polar
open Arrangement

variable {d : ℕ} (A : Chart d) (Y : Finset (Coord d))

def clusterChange (u ζ : ℝ) (θ : Direction d) := riseMax A Y (u-ζ) θ - ζ

def supportMean := ∫ θ, large Y ((normal θ).comp A) ∂uniform d

def clusterCapacity (u ζ : ℝ) :=
  capacity (uniform d) (d-2 : ℕ) (perturb (d-2) u⁻¹ (clusterChange A Y u ζ))

def clusterError (d : ℕ) (B : ℝ) := remainder (d-2) B (2*B) + betaRate d * (2*B^2)

theorem cluster_radius {B u ζ t : ℝ} (p : 0 < u) (k : 0 ≤ t)
    (b : ∀ x ∈ cluster Y, ‖embed (A x)‖ ≤ B) (h : B ≤ u-ζ)
    (θ : Direction d) :
    (u*t) • θ.val ∈ ballUnion A Y (u-ζ) ↔
      t ≤ 1 + u⁻¹ * clusterChange A Y u ζ θ := by
  rw [ball_ray A Y θ (fun x hx => (b x hx).trans h) (mul_nonneg p.le k),
    clusterChange,inv_mul_eq_div,←sub_le_iff_le_add',←sub_le_iff_le_add',le_div_iff₀ p]
  constructor <;> intro H <;> linarith

variable {B u ζ : ℝ} (hd : 3 ≤ d) (p : 0 < u) (g : 4*B ≤ u)
    (z : 0 ≤ ζ) (a : ζ ≤ B) (b : ∀ x ∈ cluster Y, ‖embed (A x)‖ ≤ B)
include hd p g z a b

omit z in
lemma cluster_mean :
    |(∫ θ, clusterChange A Y u ζ θ ∂uniform d) - (supportMean A Y - ζ)| ≤ 2*B^2/u := by
  let inst : NeZero d := ⟨by omega⟩
  let f (θ : Direction d) := large Y ((normal θ).comp A)
  have C : Continuous f := Continuous.finset_sup'_apply _ (fun x _ =>
    normal_cont.clm_apply continuous_const)
  have H := riseMax_cont A Y (u-ζ)
  have I : Integrable f (uniform d) :=
    integrableOn_univ.mp (C.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have J : Integrable (riseMax A Y (u-ζ)) (uniform d) :=
    integrableOn_univ.mp (H.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  change |(∫ θ, riseMax A Y (u-ζ) θ - ζ ∂uniform d) -
    ((∫ θ, f θ ∂uniform d) - ζ)| ≤ _
  rw [integral_sub J (integrable_const _),integral_const,probReal_univ,one_smul,
    sub_sub_sub_cancel_right,←integral_sub J I,←Real.norm_eq_abs]
  have F : 0 < u-ζ := by linarith
  have E : B^2/(u-ζ) ≤ 2*B^2/u := by
    rw [div_le_div_iff₀ F p]
    nlinarith [mul_nonneg (sq_nonneg B) (show 0 ≤ u-2*ζ by linarith)]
  apply (norm_integral_le_of_norm_le_const (C := 2*B^2/u)
    (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs]
      exact (riseMax_bounds A Y b (by linarith) F θ).2.2.trans E)).trans
  rw [probReal_univ,mul_one]

theorem cluster_variation :
    |u*(clusterCapacity A Y u ζ - 1) - betaRate d * (supportMean A Y - ζ)| ≤
      clusterError d B / u := by
  let inst : NeZero d := ⟨by omega⟩
  let f := clusterChange A Y u ζ
  have C : Continuous f := (riseMax_cont A Y (u-ζ)).sub continuous_const
  have I : ∀ θ, |f θ| ≤ B := by
    intro θ
    have H := riseMax_bounds A Y b (r := u-ζ) (by linarith) (by linarith) θ
    change |riseMax A Y (u-ζ) θ - ζ| ≤ B
    exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2.1]⟩
  have J : ∀ θ φ, |f θ-f φ| ≤ 2*B*dist θ φ := by
    intro θ φ
    unfold f clusterChange
    rw [sub_sub_sub_cancel_right]
    exact riseMax_lip A Y b (by linarith) θ φ
  have L : |u⁻¹| * B ≤ 1/2 := by
    rw [abs_of_pos (inv_pos.mpr p),inv_mul_eq_div,div_le_iff₀ p]
    linarith
  have V := first_variation (uniform d) (n := d-2) (by omega) L I
    (by linarith : 0 ≤ 2*B) C J
  have H := cluster_mean A Y hd p g a b
  let M := ∫ θ, f θ ∂uniform d
  have N : ((d-2:ℕ):ℝ) = betaRate d := by rw [betaRate,Nat.cast_sub (by omega)];norm_num
  change |clusterCapacity A Y u ζ - (1+((d-2:ℕ):ℝ)*u⁻¹*M)| ≤ _ at V
  rw [N] at V
  have K : |u*(clusterCapacity A Y u ζ-1)-betaRate d*M| ≤
      remainder (d-2) B (2*B)/u := by
    have R := mul_le_mul_of_nonneg_left V p.le
    rw [←abs_of_pos p,←abs_mul,abs_of_pos p] at R
    convert R using 1
    · congr 1
      field_simp
      ring
    field_simp
  have W := mul_le_mul_of_nonneg_left H (betaRate_pos hd).le
  rw [←abs_of_pos (betaRate_pos hd),←abs_mul,abs_of_pos (betaRate_pos hd)] at W
  rw [show u*(clusterCapacity A Y u ζ - 1) - betaRate d * (supportMean A Y - ζ) =
    (u*(clusterCapacity A Y u ζ - 1)-betaRate d*M) +
      betaRate d*(M - (supportMean A Y - ζ)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add K W).trans ?_)
  unfold clusterError
  exact le_of_eq (by ring)

end Polar
end KiwiLean.S0003
