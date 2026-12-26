import KiwiLean.S0003.OffsetBallRadial
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! The radial approximation for genuine balls in a real inner-product
space, including the exact finite union readout of the ray. -/
namespace KiwiLean.S0003
open scoped RealInnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def transverseSq (θ y : H) := ‖y‖^2 - ⟪θ,y⟫^2
def rayExtent (r δ : ℝ) (θ y : H) := radialRoot r δ ⟪θ,y⟫ (transverseSq θ y)

theorem transverseSq_bounds (θ y : H) (hθ : ‖θ‖=1) :
    0 ≤ transverseSq θ y ∧ transverseSq θ y ≤ ‖y‖^2 := by
  have ha := abs_real_inner_le_norm θ y
  rw [hθ,one_mul] at ha
  have hs : |⟪θ,y⟫|^2 ≤ ‖y‖^2 :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr ha
  rw [sq_abs] at hs
  unfold transverseSq
  exact ⟨sub_nonneg.mpr hs,sub_le_self _ (sq_nonneg _)⟩

theorem actual_ray_square (θ y : H) (hθ : ‖θ‖=1) (t δ : ℝ) :
    ‖t • θ - δ • y‖^2 = (t-δ*⟪θ,y⟫)^2+δ^2*transverseSq θ y := by
  rw [norm_sub_sq_real, norm_smul,norm_smul, hθ, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
  unfold transverseSq
  ring

theorem ray_mem_actual_ball (θ y : H) (hθ : ‖θ‖=1)
    (r δ t B : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ δ) (hB : ‖y‖ ≤ B)
    (hsmall : δ*B ≤ r) (ht : 0 ≤ t) :
    ‖t • θ-δ • y‖ ≤ r ↔ t ≤ rayExtent r δ θ y := by
  have hnorm : δ*‖y‖ ≤ r := (mul_le_mul_of_nonneg_left hB hd).trans hsmall
  have hsq := (sq_le_sq₀ (mul_nonneg hd (norm_nonneg _)) hr).mpr hnorm
  rw [mul_pow] at hsq
  have hq := transverseSq_bounds θ y hθ
  have hdisc : 0 ≤ r^2-δ^2*transverseSq θ y := by
    have hh := mul_le_mul_of_nonneg_left hq.2 (sq_nonneg δ)
    linarith
  have hcenter : (δ*⟪θ,y⟫)^2 + δ^2*transverseSq θ y ≤ r^2 := by
    unfold transverseSq
    nlinarith only [hsq]
  rw [← sq_le_sq₀ (norm_nonneg _) hr, actual_ray_square θ y hθ]
  exact ray_mem_ball_iff r δ _ _ t hdisc hcenter ht

theorem actual_microscopic_radial (θ y : H) (hθ : ‖θ‖=1)
    (ζ δ B : ℝ) (hd : 0 ≤ δ) (hB : ‖y‖ ≤ B)
    (hr : 1/2 ≤ 1-ζ*δ) (hsmall : δ*B ≤ 1-ζ*δ) :
    |rayExtent (1-ζ*δ) δ θ y - (1-ζ*δ+δ*⟪θ,y⟫)| ≤ 2*B^2*δ^2 := by
  have hb : 0 ≤ B := (norm_nonneg y).trans hB
  have hq := transverseSq_bounds θ y hθ
  have hB2 := (sq_le_sq₀ (norm_nonneg y) hb).mpr hB
  have hbound := mul_le_mul_of_nonneg_left hB2 (sq_nonneg δ)
  have hsq := (sq_le_sq₀ (mul_nonneg hd hb) (by linarith : 0 ≤ 1-ζ*δ)).mpr hsmall
  rw [mul_pow] at hsq
  have hdisc : 0 ≤ (1-ζ*δ)^2-δ^2*transverseSq θ y := by
    have hh := mul_le_mul_of_nonneg_left hq.2 (sq_nonneg δ)
    linarith
  exact microscopic_radial_error ζ δ _ _ B hq.1 (hq.2.trans hB2) hr hdisc

theorem union_ray_read {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (Y : ι → H)
    (θ : H) (hθ : ‖θ‖=1) (r δ B t : ℝ)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hB : ∀ i ∈ S, ‖Y i‖ ≤ B)
    (hsmall : δ*B ≤ r) (ht : 0 ≤ t) :
    (∃ i ∈ S, ‖t • θ-δ • Y i‖ ≤ r) ↔
      t ≤ S.sup' hS (fun i => rayExtent r δ θ (Y i)) := by
  classical
  rw [Finset.le_sup'_iff]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,(ray_mem_actual_ball θ (Y i) hθ r δ t B hr hd (hB i hi) hsmall ht).mp h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,(ray_mem_actual_ball θ (Y i) hθ r δ t B hr hd (hB i hi) hsmall ht).mpr h⟩

#print axioms actual_ray_square
#print axioms ray_mem_actual_ball
#print axioms actual_microscopic_radial
#print axioms union_ray_read
end
end KiwiLean.S0003
