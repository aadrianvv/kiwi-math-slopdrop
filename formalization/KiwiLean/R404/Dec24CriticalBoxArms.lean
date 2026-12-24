import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R398.DiskNormalize
/-! R398's sharp planar one-arm critical normalization, used only in its weaker form:
uniform two-sided bounds for the true all-black axial root cluster. This is
not an assertion that the disk and axial-rhombus limiting constants agree. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped Topology
def BoxPowers (p:Set.Icc (0:ℝ) 1)(k K:ℝ)(n:ℕ):Prop :=
  k*(n:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 n) ∧
  (siteLaw p).real (fullPlaneArm 0 n) ≤ K*(n:ℝ)^(-armExponent)
theorem critical_box_powers {c:ℝ}(cp:0<c)
    (sharp:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) :
    ∃ k K:ℝ,0<k ∧ 0<K ∧ ∀ n:ℕ,0<n → BoxPowers critical k K n := by
  obtain ⟨x,tail⟩:=eventually_atTop.mp ((sharp.eventually_const_lt (half_lt_self cp)).and
    (sharp.eventually_lt_const (show c<c+1 by linarith)))
  let D:ℝ:=max x 2
  have D2:2≤D:=le_max_right _ _
  have dp:0<D:=by linarith only [D2]
  have ex:0<armExponent:=by norm_num [armExponent]
  let k:=c/2*D^(-armExponent);let K:=max ((2*D)^armExponent) ((c+1)*2^armExponent)
  refine ⟨k,K,mul_pos (half_pos cp) (Real.rpow_pos_of_pos dp _),
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) dp) _).trans_le (le_max_left _ _),?_⟩
  intro n hn
  have n1:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have dn:=mul_pos dp np
  have sand:=box_arm_sandwich critical hn
  rw [←origin_fullPlaneArm_eq_radius hn] at sand
  have mono {u v:ℝ}(le:u≤v):diskProb v≤diskProb u:=by
    apply measureReal_mono (μ:=siteLaw critical)
    rintro ω ⟨t,op,far⟩; exact ⟨t,op,le.trans far⟩
    exact measure_ne_top _ _
  constructor
  · have lower: c/2<(D*n)^armExponent*diskProb (D*n):=(tail (D*n) ((le_max_left _ _).trans (le_mul_of_one_le_right dp.le n1))).1
    have est: c/2*(D*(n:ℝ))^(-armExponent) ≤ diskProb (D*n):=by
      rw [Real.rpow_neg dn.le,←div_eq_mul_inv]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos dn _)).mpr (by linarith only [lower])
    change c/2*D^(-armExponent)*(n:ℝ)^(-armExponent)≤_
    rw [mul_assoc,←Real.mul_rpow dp.le np.le]
    exact (est.trans (mono (mul_le_mul_of_nonneg_right D2 np.le))).trans sand.1
  · let r := (n:ℝ)/2
    have rp:0<r:=half_pos np
    rw [Real.rpow_neg np.le,←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos np _)).mpr
    by_cases small:r≤D
    · have nb:(n:ℝ)≤2*D:=by dsimp [r] at small;linarith
      have prob:(siteLaw critical).real (fullPlaneArm 0 n)≤1:=measureReal_le_one
      exact (mul_le_of_le_one_left (Real.rpow_nonneg np.le _) prob).trans
        ((Real.rpow_le_rpow np.le nb ex.le).trans (le_max_left _ _))
    · have tailR: r^armExponent*diskProb r≤c+1:=(tail r ((le_max_left _ _).trans (not_le.mp small).le)).2.le
      have f:(n:ℝ)=r*2:=by dsimp [r];ring
      calc
        _ ≤ diskProb r*(n:ℝ)^armExponent := mul_le_mul_of_nonneg_right sand.2 (Real.rpow_nonneg np.le _)
        _ = (r^armExponent*diskProb r)*2^armExponent := by
          conv_lhs => rw [f,Real.mul_rpow rp.le (by norm_num:0≤(2:ℝ))]
          ring
        _ ≤ (c+1)*2^armExponent := mul_le_mul_of_nonneg_right tailR (Real.rpow_nonneg (by norm_num) _)
        _ ≤ K := le_max_right _ _
#print axioms critical_box_powers
end KiwiLean.R404.Triangular.OrdinaryArms
