import KiwiLean.R007.LocalInversion
import KiwiLean.R007.BlockLocal
/-! Genuine high-frequency and Gaussian main-arc domination in standard
deviation coordinates for the weighted independent geometric counts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

theorem normalized_arc_envelope (N b:ℕ) (hN:1≤N) (p:Fin (2*N)→unitInterval)
    (hp:∀i,p i≠0) {r s:ℝ} (hr:0<r) (hs:0<s) (hfloor:∀i,r≤1-(p i:ℝ))
    (n:ℕ) (z:ℝ) (hz:|z|≤Real.pi*s) :
    ‖atomIntegrand (chargeLaw b p) n (z/s)‖ ≤
    Real.exp (-(r*(N:ℝ)/32)*min 1 (((N:ℝ)*|z|/(2*s))^2)) := by
  rw [atomIntegrand_norm,chargeLaw_char]
  have h : |z/s/2|≤Real.pi/2 := by
    rw [abs_div,abs_div,abs_of_pos hs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hs).mpr hz) (by norm_num)
  have E := block_characteristic_bound N b hN p hp r hr.le hfloor (z/s/2) h
  have K : (N:ℝ)*|z/s/2|=(N:ℝ)*|z|/(2*s) := by
    rw [abs_div,abs_div,abs_of_pos hs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  rw [K] at E
  convert E using 2; ring

theorem normalized_arc_near (N b:ℕ) (hN:1≤N) (p:Fin (2*N)→unitInterval)
    (hp:∀i,p i≠0) {r s A:ℝ} (hr:0<r) (hs:0<s) (hA:0<A) (hfloor:∀i,r≤1-(p i:ℝ))
    (hScale:s^2≤A*(N:ℝ)^3) (n:ℕ) (z:ℝ) (hz:|z|≤2*s/(N:ℝ))
    (hNy:|z|≤Real.pi*s) :
    ‖atomIntegrand (chargeLaw b p) n (z/s)‖ ≤ Real.exp (-(r/(128*A))*z^2) := by
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have B := normalized_arc_envelope N b hN p hp hr hs hfloor n z hNy
  have x0 : 0≤(N:ℝ)*|z|/(2*s) := by positivity
  have x1 : (N:ℝ)*|z|/(2*s)≤1 := (div_le_one (by positivity)).mpr (by
    linarith only [(le_div_iff₀ nn).mp hz])
  rw [min_eq_right (pow_le_one₀ x0 x1)] at B
  refine B.trans (Real.exp_le_exp.mpr ?_)
  have C : r/(128*A) ≤ r*(N:ℝ)^3/(128*s^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hScale hr.le]
  have V : -(r*(N:ℝ)/32)*(((N:ℝ)*|z|/(2*s))^2)=-(r*(N:ℝ)^3/(128*s^2))*z^2 := by
    rw [div_pow,mul_pow,sq_abs]; ring
  rw [V];exact mul_le_mul_of_nonneg_right (neg_le_neg C) (sq_nonneg _)

theorem normalized_arc_far (N b:ℕ) (hN:1≤N) (p:Fin (2*N)→unitInterval)
    (hp:∀i,p i≠0) {r s:ℝ} (hr:0<r) (hs:0<s) (hfloor:∀i,r≤1-(p i:ℝ))
    (n:ℕ) (z:ℝ) (hz:2*s/(N:ℝ)≤|z|) (hNy:|z|≤Real.pi*s) :
    ‖atomIntegrand (chargeLaw b p) n (z/s)‖ ≤ Real.exp (-(r*(N:ℝ)/32)) := by
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have B := normalized_arc_envelope N b hN p hp hr hs hfloor n z hNy
  have x1 : 1≤(N:ℝ)*|z|/(2*s) := (one_le_div (by positivity)).mpr (by
    linarith only [(div_le_iff₀ nn).mp hz])
  rwa [min_eq_left (one_le_pow₀ x1),mul_one] at B

#print axioms normalized_arc_near
#print axioms normalized_arc_far
end KiwiLean.R007.BlockFourier
