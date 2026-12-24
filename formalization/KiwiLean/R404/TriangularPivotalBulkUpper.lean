import KiwiLean.R404.TriangularPivotalUpperBasics
import KiwiLean.R404.TriangularPivotalShellSum

/-! # The bulk pointwise Russo estimate

On a bulk band at max-norm distance d, the short source and the
distant annular one-arms exactly cancel their two d-powers.
The remaining local exponent is -5/4. The finitely many small
values of d use a fixed-radius annulus, including the origin
pivotal via the separate exact one-site factor. -/

namespace KiwiLean.R404.Triangular.Pivotal

open Set Real MeasureTheory
open scoped ENNReal Classical
noncomputable section

def bulkLargeConstant (K : ℝ) : ℝ :=
  4*K^3*(8:ℝ)^armExponent*(16:ℝ)^(5/4:ℝ)*(16:ℝ)^armExponent*(2:ℝ)^(5/4:ℝ)

def bulkSmallConstant (K : ℝ) : ℝ :=
  (K*(512:ℝ)^armExponent+4*K*(8:ℝ)^armExponent)*(32:ℝ)^(5/4:ℝ)

theorem ArmPower.bulk_large {p : Set.Icc (0:ℝ) 1} {r K : ℝ} (H : ArmPower p r K)
    (hr : 65536≤r) (x : Site) (nl : 32≤latticeDist 0 x)
    (nr : (latticeDist 0 x:ℝ)≤r/64) :
    pivotalProb p r x≤bulkLargeConstant K*r^(-armExponent)*(bulkDistance x)^(-(5/4:ℝ)) := by
  let n := latticeDist 0 x
  let u := n/4
  let k := n/8
  let s := 2*n
  let t := ⌊r/4⌋₊
  have K0 : 0≤K := zero_le_one.trans H.scale
  have r0 : 0<r := by linarith only [hr]
  have an : 0≤armExponent := by norm_num [armExponent]
  have hn : 32≤n := nl
  have n0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have nx : x≠0 := by
    intro eq
    rw [eq,latticeDist_self] at nl
    omega
  have nu : 1≤u := by dsimp [u];omega
  have nk : 1≤k := by dsimp [k];omega
  have ns : 2≤s := by dsimp [s];omega
  have ur : (u:ℝ)≤(n:ℝ) := by exact_mod_cast (show u≤n by dsimp [u];omega)
  have kr : (k:ℝ)≤(n:ℝ) := by exact_mod_cast (show k≤n by dsimp [k];omega)
  have tr : (t:ℝ)≤r/4 := Nat.floor_le (by linarith only [hr])
  have tl : r/8≤(t:ℝ) := by
    have e := Nat.lt_floor_add_one (r/4)
    linarith only [hr,e]
  have sc : (s:ℝ)=2*(n:ℝ) := by exact_mod_cast (show s=2*n from rfl)
  have st : s≤t := by
    exact_mod_cast (show (s:ℝ)≤(t:ℝ) by linarith only [sc,nr,tl,hr])
  have outside : 2*(t:ℝ)<r := by linarith only [tr,r0]
  have margin : euclideanRadius x+2*(k:ℝ)<r := by
    have b := euclideanRadius_le_two_latticeDist_zero x
    linarith only [b,kr,nr,hr]
  have prev : u+1<latticeDist 0 x := by change u+1<n;dsimp [u];omega
  have near : k<latticeDist x 0 := by rw [latticeDist_comm x 0];change k<n;dsimp [k];omega
  have gap : latticeDist 0 x+k<s := by change n+k<s;dsimp [k,s];omega
  have sep : u+k<latticeDist 0 x := by change u+k<n;dsimp [u,k];omega
  have arm := H.one u nu (by linarith only [ur,nr,hr])
  have four := H.four x k nk (by linarith only [kr,nr,hr])
  have ann := H.annOne s t ns st (by linarith only [tr,hr])
  have uL : (n:ℝ)/8≤(u:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    exact_mod_cast (show n≤u*8 by dsimp [u];omega)
  have kL : (n:ℝ)/16≤(k:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    exact_mod_cast (show n≤k*16 by dsimp [k];omega)
  have A := arm.trans (mul_le_mul_of_nonneg_left
    (negative_power_of_div_le n0 (by norm_num) an uL) K0)
  have F := four.trans (mul_le_mul_of_nonneg_left
    (negative_power_of_div_le n0 (by norm_num) (by norm_num : (0:ℝ)≤5/4) kL) K0)
  have NR : K*((2:ℝ)^armExponent*(n:ℝ)^armExponent*(r/8)^(-armExponent)) =
      K*((16:ℝ)^armExponent*(n:ℝ)^armExponent*r^(-armExponent)) := by
    have e : (2:ℝ)^armExponent*(8:ℝ)^armExponent=(16:ℝ)^armExponent := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤8)]
      norm_num
    rw [Real.div_rpow r0.le (by norm_num : (0:ℝ)≤8)]
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤8),div_inv_eq_mul]
    calc
      _ = K*(((2:ℝ)^armExponent*(8:ℝ)^armExponent)*(n:ℝ)^armExponent*r^(-armExponent)) := by ring
      _ = _ := by rw [e]
  -- Apply the ratio comparison directly at outer base r/8.
  have N' : (siteLaw p).real {ω | OpenAnnulus ω 0 s t}≤
      K*((16:ℝ)^armExponent*(n:ℝ)^armExponent*r^(-armExponent)) := by
    have c := ratio_power_le (Nat.cast_nonneg s) (Nat.cast_nonneg t)
      (by linarith only [hr] : (0:ℝ)≤r/8) (by norm_num : (0:ℝ)≤2) an
      (le_of_eq sc) tl (by linarith only [hr]) n0.le
    have hh := ann.trans (mul_le_mul_of_nonneg_left c K0)
    rwa [NR] at hh
  have hprod := bulk_product p r0 nx prev nk near margin ns st gap sep outside
  have hf1 : 0≤K*((8:ℝ)^armExponent*(n:ℝ)^(-armExponent)) := by positivity
  have hf2 : 0≤K*((16:ℝ)^(5/4:ℝ)*(n:ℝ)^(-(5/4:ℝ))) := by positivity
  have prod := mul_le_mul (mul_le_mul A F measureReal_nonneg hf1) N'
    measureReal_nonneg (mul_nonneg hf1 hf2)
  have canc : (n:ℝ)^(-armExponent)*(n:ℝ)^armExponent=1 := by
    rw [← Real.rpow_add n0,neg_add_cancel,Real.rpow_zero]
  have comp : (n:ℝ)^(-(5/4:ℝ))≤(2:ℝ)^(5/4:ℝ)*(bulkDistance x)^(-(5/4:ℝ)) :=
    negative_power_of_div_le (by unfold bulkDistance;positivity) (by norm_num)
      (by norm_num) (by
        unfold bulkDistance
        change (1+(n:ℝ))/2≤(n:ℝ)
        have h : (32:ℝ)≤n := by exact_mod_cast hn
        linarith only [h])
  calc
    _ ≤ 4*((siteLaw p).real (fullPlaneArm 0 u)*(siteLaw p).real {ω | FourBox ω x k}*
      (siteLaw p).real {ω | OpenAnnulus ω 0 s t}) := pivotalProb_le_four_mul p H.pHigh hprod
    _ ≤ _ := mul_le_mul_of_nonneg_left prod (by norm_num)
    _ = (4*K^3*(8:ℝ)^armExponent*(16:ℝ)^(5/4:ℝ)*(16:ℝ)^armExponent*r^(-armExponent))*
        ((n:ℝ)^(-armExponent)*(n:ℝ)^armExponent)*(n:ℝ)^(-(5/4:ℝ)) := by ring
    _ ≤ _ := by
      rw [canc,mul_one]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left comp (by positivity)
        _ = _ := by unfold bulkLargeConstant;ring

theorem ArmPower.bulk_small {p : Set.Icc (0:ℝ) 1} {r K : ℝ} (H : ArmPower p r K)
    (hr : 65536≤r) (x : Site) (nl : latticeDist 0 x<32) :
    pivotalProb p r x≤bulkSmallConstant K*r^(-armExponent)*(bulkDistance x)^(-(5/4:ℝ)) := by
  let t := ⌊r/4⌋₊
  have K0 : 0≤K := zero_le_one.trans H.scale
  have r0 : 0<r := by linarith only [hr]
  have an : 0≤armExponent := by norm_num [armExponent]
  have tr : (t:ℝ)≤r/4 := Nat.floor_le (by linarith only [hr])
  have tl : r/8≤(t:ℝ) := by
    have e := Nat.lt_floor_add_one (r/4)
    linarith only [hr,e]
  have t64 : 64≤t := by exact_mod_cast (show (64:ℝ)≤(t:ℝ) by linarith only [tl,hr])
  have comp : 1≤(32:ℝ)^(5/4:ℝ)*(bulkDistance x)^(-(5/4:ℝ)) := by
    have bound : bulkDistance x ≤32 := by
      unfold bulkDistance
      exact_mod_cast (show 1+latticeDist 0 x≤32 by omega)
    have h := negative_power_of_div_le (show 0<bulkDistance x by unfold bulkDistance;positivity)
      (by norm_num : (0:ℝ)<32) (by norm_num : (0:ℝ)≤5/4) (x:=1)
      (show bulkDistance x/32≤1 by linarith only [bound])
    rwa [Real.one_rpow] at h
  have cost : pivotalProb p r x ≤ (K*(512:ℝ)^armExponent+4*K*(8:ℝ)^armExponent)*r^(-armExponent) := by
    by_cases hz : x=0
    · subst x
      have A := origin_pivotal_le_open_arm p r0 H.pLow
        (show 2*(t:ℝ)≤r by linarith only [tr,r0])
      have P := H.one t (by omega) (by linarith only [tr,r0])
      have pow := negative_power_of_div_le r0 (by norm_num : (0:ℝ)<8) an tl
      have h := A.trans (mul_le_mul_of_nonneg_left
        (P.trans (mul_le_mul_of_nonneg_left pow K0)) (by norm_num))
      nlinarith only [h,show 0≤K*(512:ℝ)^armExponent*r^(-armExponent) by positivity]
    · have A := small_nonzero_pivotal_le_annulus p r0 hz
        (by norm_num : 2≤64) t64 (by omega) (show 2*(t:ℝ)<r by linarith only [tr,r0])
      have P := H.annOne 64 t (by norm_num) t64 (by linarith only [tr,r0])
      have le : (64:ℝ)/(t:ℝ)≤(512:ℝ)/r := by
        calc
          _ ≤ (64:ℝ)/(r/8) := div_le_div_of_nonneg_left (by norm_num) (by positivity) tl
          _ = _ := by ring
      have rpow := Real.rpow_le_rpow (by positivity : 0≤(64:ℝ)/(t:ℝ)) le an
      rw [Real.div_rpow (by norm_num : (0:ℝ)≤512) r0.le] at rpow
      have pp : ((64:ℝ)/(t:ℝ))^armExponent≤(512:ℝ)^armExponent*r^(-armExponent) := by
        simpa only [Real.rpow_neg r0.le,div_eq_mul_inv] using rpow
      have h := A.trans (P.trans (mul_le_mul_of_nonneg_left pp K0))
      nlinarith only [h,show 0≤4*K*(8:ℝ)^armExponent*r^(-armExponent) by positivity]
  refine cost.trans ?_
  calc
    _ = ((K*(512:ℝ)^armExponent+4*K*(8:ℝ)^armExponent)*r^(-armExponent))*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left comp (by positivity)
    _ = _ := by unfold bulkSmallConstant;ring

end
end KiwiLean.R404.Triangular.Pivotal

