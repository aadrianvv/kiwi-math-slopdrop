import KiwiLean.R404.TriangularPivotalUpperBasics
import KiwiLean.R404.TriangularPivotalShellSum

/-! # The pointwise cutoff-band estimate

At Euclidean depth l, the local four-arm factor is l^(-5/4)
and the annular three-arm factor is (l/r)^(5/16). The exact
source arm contributes r^(-5/48). For bounded l the four-arm
test is not needed. -/

namespace KiwiLean.R404.Triangular.Pivotal

open Set Real MeasureTheory
open scoped ENNReal Classical
noncomputable section

def outerLargeConstant (K : ℝ) : ℝ :=
  4*K^3*(1024:ℝ)^armExponent*(8192:ℝ)^(5/4:ℝ)*(512:ℝ)^(5/16:ℝ)
def outerSmallConstant (K : ℝ) : ℝ :=
  K^2*(1024:ℝ)^armExponent*(1024:ℝ)^(5/16:ℝ)*(4096:ℝ)^(15/16:ℝ)

structure OuterScales (r : ℝ) (x : Site) where
  u : ℕ
  t : ℕ
  uOne : 1≤u
  tTwo : 2≤t
  uBefore : u+1<latticeDist 0 x
  tBefore : t<latticeDist x 0
  separated : u+t<latticeDist 0 x
  uLow : r/1024≤(u:ℝ)
  tLow : r/512≤(t:ℝ)
  tDist : (latticeDist 0 x:ℝ)/8≤(t:ℝ)
  uHigh : (u:ℝ)≤2*r
  tHigh : (t:ℝ)≤2*r

theorem outer_scales_exists {r : ℝ} (hr : 65536≤r) {x : Site}
    (inside : x∈euclideanRussoDisk r) (far : r/64 < (latticeDist 0 x:ℝ)) :
    Nonempty (OuterScales r x) := by
  let d := latticeDist 0 x
  let u := d/8
  let t := d/4
  have far' : r/64 < (d:ℝ) := far
  have Hd : (d:ℝ) ≤ 2*(r+1) := by
    have le : (d:ℝ) ≤2*euclideanRadius x := by
      simpa only [d,latticeDist,sub_zero] using latticeRadius_le_twice_euclidean x
    have hi : euclideanRadius x<r+1 := inside
    linarith only [le,hi]
  have dlo : 32≤d := by
    exact_mod_cast (show (32:ℝ)≤(d:ℝ) by linarith only [far',hr])
  have uL : (d:ℝ)/16≤(u:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    exact_mod_cast (show d≤u*16 by dsimp [u];omega)
  have tL : (d:ℝ)/8≤(t:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    exact_mod_cast (show d≤t*8 by dsimp [t];omega)
  have uU : (u:ℝ)*2≤(d:ℝ) := by exact_mod_cast (show u*2≤d by dsimp [u];omega)
  have tU : (t:ℝ)*2≤(d:ℝ) := by exact_mod_cast (show t*2≤d by dsimp [t];omega)
  refine ⟨⟨u,t,by dsimp [u];omega,by dsimp [t];omega,?_,?_,?_,?_,?_,tL,?_,?_⟩⟩
  · change u+1<d
    dsimp [u]
    omega
  · rw [latticeDist_comm x 0]
    change t<d
    dsimp [t]
    omega
  · change u+t<d
    dsimp [u,t]
    omega
  · linarith only [far',uL]
  · linarith only [far',tL]
  · linarith only [Hd,uU,hr]
  · linarith only [Hd,tU,hr]

private theorem triple_power_scale {r : ℝ} (r0 : 0<r) :
    (r/512)^(-(5/16:ℝ))=(512:ℝ)^(5/16:ℝ)*r^(-(5/16:ℝ)) := by
  rw [Real.div_rpow r0.le (by norm_num : (0:ℝ)≤512),Real.rpow_neg (by norm_num : (0:ℝ)≤512),
    div_inv_eq_mul,mul_comm]

theorem ArmPower.outer_large {p : Set.Icc (0:ℝ) 1} {r K : ℝ} (H : ArmPower p r K)
    (hr : 65536≤r) {x : Site} (inside : x∈euclideanRussoDisk r)
    (far : r/64 < (latticeDist 0 x:ℝ)) (deep : 4096≤cutoffDepth r x) :
    pivotalProb p r x≤outerLargeConstant K*r^(-armExponent-5/16)*(cutoffDepth r x)^(-(15/16:ℝ)) := by
  obtain ⟨S⟩ := outer_scales_exists hr inside far
  let l := cutoffDepth r x
  let k := ⌊l/4096⌋₊
  let s := 2*k+2
  have r0 : 0<r := by linarith only [hr]
  have K0 : 0≤K := zero_le_one.trans H.scale
  have an : 0≤armExponent := by norm_num [armExponent]
  have ld : 4096≤l := deep
  have l0 : 0<l := by linarith only [ld]
  have lR : l≤r := max_le (by linarith only [hr]) (sub_le_self _ (norm_nonneg _))
  have eq : l=r-euclideanRadius x := by
    by_cases h : 1≤r-euclideanRadius x
    · exact max_eq_right h
    · have h' : l=1 := max_eq_left (le_of_not_ge h)
      linarith only [ld,h']
  have hx : x≠0 := by
    intro e
    rw [e,latticeDist_self,Nat.cast_zero] at far
    linarith only [far,hr]
  have kOne : 1≤k := (Nat.le_floor_iff (by positivity)).mpr (by simp only [Nat.cast_one];linarith only [ld])
  have ku : (k:ℝ)≤l/4096 := Nat.floor_le (by positivity)
  have kl : l/8192≤(k:ℝ) := by
    have L := Nat.lt_floor_add_one (l/4096)
    have one : (1:ℝ)≤(k:ℝ) := by exact_mod_cast kOne
    linarith only [L,one]
  have sEq : (s:ℝ)=2*(k:ℝ)+2 := by exact_mod_cast (show s=2*k+2 from rfl)
  have sL : (s:ℝ)≤l := by linarith only [sEq,ku,ld]
  have st : s≤S.t := by
    exact_mod_cast (show (s:ℝ)≤(S.t:ℝ) by linarith only [sEq,ku,lR,S.tLow,hr])
  have hmargin : euclideanRadius x+2*(k:ℝ)<r := by linarith only [eq,ku,l0]
  have hkR : (k:ℝ)≤2*r := by linarith only [ku,lR,hr]
  have hs2 : 2≤s := by dsimp [s];omega
  have hks : k<s := by dsimp [s];omega
  have A := (H.one S.u S.uOne S.uHigh).trans
    (mul_le_mul_of_nonneg_left (negative_power_of_div_le r0 (by norm_num) an S.uLow) K0)
  have F := (H.four x k kOne hkR).trans (mul_le_mul_of_nonneg_left
    (negative_power_of_div_le l0 (by norm_num) (by norm_num : (0:ℝ)≤5/4) kl) K0)
  have P := ratio_power_le (Nat.cast_nonneg s) (Nat.cast_nonneg S.t)
    (show (0:ℝ)≤r/512 by positivity) (show (0:ℝ)≤1 by norm_num) (by norm_num : (0:ℝ)≤5/16)
    (by simpa only [one_mul] using sL) S.tLow (by positivity) l0.le
  rw [Real.one_rpow,one_mul,triple_power_scale r0] at P
  have G := (H.three x s S.t hs2 st S.tHigh).trans (mul_le_mul_of_nonneg_left P K0)
  have gprod := outer_product p r0 hx S.uBefore kOne hks hmargin hs2 st S.tBefore S.separated
  have A0 : 0≤K*((1024:ℝ)^armExponent*r^(-armExponent)) := by positivity
  have F0 : 0≤K*((8192:ℝ)^(5/4:ℝ)*l^(-(5/4:ℝ))) := by positivity
  have prod := mul_le_mul (mul_le_mul A F measureReal_nonneg A0) G
    measureReal_nonneg (mul_nonneg A0 F0)
  have er : r^(-armExponent)*r^(-(5/16:ℝ))=r^(-armExponent-5/16) := by
    rw [← Real.rpow_add r0,sub_eq_add_neg]
  have el : l^(-(5/4:ℝ))*l^(5/16:ℝ)=l^(-(15/16:ℝ)) := by
    rw [← Real.rpow_add l0]
    congr 1
    norm_num
  calc
    _ ≤ 4*((siteLaw p).real (fullPlaneArm 0 S.u)*(siteLaw p).real {ω | FourBox ω x k}*
      (siteLaw p).real {ω | ThreeAnnulus ω x s S.t}) := pivotalProb_le_four_mul p H.pHigh gprod
    _ ≤ _ := mul_le_mul_of_nonneg_left prod (by norm_num)
    _ = outerLargeConstant K*(r^(-armExponent)*r^(-(5/16:ℝ)))*(l^(-(5/4:ℝ))*l^(5/16:ℝ)) := by
      unfold outerLargeConstant
      ring
    _ = _ := by rw [er,el]

theorem ArmPower.outer_small {p : Set.Icc (0:ℝ) 1} {r K : ℝ} (H : ArmPower p r K)
    (hr : 65536≤r) {x : Site} (inside : x∈euclideanRussoDisk r)
    (far : r/64 < (latticeDist 0 x:ℝ)) (shallow : cutoffDepth r x<4096) :
    pivotalProb p r x≤outerSmallConstant K*r^(-armExponent-5/16)*(cutoffDepth r x)^(-(15/16:ℝ)) := by
  obtain ⟨S⟩ := outer_scales_exists hr inside far
  let l := cutoffDepth r x
  have l0 : 0<l := zero_lt_one.trans_le (le_max_left _ _)
  have r0 : 0<r := by linarith only [hr]
  have K0 : 0≤K := zero_le_one.trans H.scale
  have an : 0≤armExponent := by norm_num [armExponent]
  have hx : x≠0 := by
    intro e
    rw [e,latticeDist_self,Nat.cast_zero] at far
    linarith only [far,hr]
  have A := (H.one S.u S.uOne S.uHigh).trans
    (mul_le_mul_of_nonneg_left (negative_power_of_div_le r0 (by norm_num) an S.uLow) K0)
  have ratio : (2:ℝ)/(S.t:ℝ)≤(1024:ℝ)/r := by
    calc
      _ ≤ (2:ℝ)/(r/512) := div_le_div_of_nonneg_left (by norm_num) (by positivity) S.tLow
      _ = _ := by ring
  have pr := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)/(S.t:ℝ)) ratio (by norm_num : (0:ℝ)≤5/16)
  rw [Real.div_rpow (by norm_num : (0:ℝ)≤1024) r0.le] at pr
  have pr' : ((2:ℝ)/(S.t:ℝ))^(5/16:ℝ)≤(1024:ℝ)^(5/16:ℝ)*r^(-(5/16:ℝ)) := by
    simpa only [Real.rpow_neg r0.le,div_eq_mul_inv] using pr
  have G := (H.three x 2 S.t (by norm_num) S.tTwo S.tHigh).trans (mul_le_mul_of_nonneg_left pr' K0)
  have prod := mul_le_mul A G measureReal_nonneg
    (show 0≤K*((1024:ℝ)^armExponent*r^(-armExponent)) by positivity)
  have er : r^(-armExponent)*r^(-(5/16:ℝ))=r^(-armExponent-5/16) := by
    rw [← Real.rpow_add r0,sub_eq_add_neg]
  have comp : 1≤(4096:ℝ)^(15/16:ℝ)*l^(-(15/16:ℝ)) := by
    have h := negative_power_of_div_le (x:=1) l0 (by norm_num : (0:ℝ)<4096)
      (by norm_num : (0:ℝ)≤15/16) (show l/4096≤1 by linarith only [show l<4096 from shallow])
    rwa [Real.one_rpow] at h
  calc
    _ ≤ _ := outer_product_without_inner p r0 hx S.uBefore (by norm_num) S.tTwo S.tBefore S.separated
    _ ≤ _ := prod
    _ = K^2*(1024:ℝ)^armExponent*(1024:ℝ)^(5/16:ℝ)*(r^(-armExponent)*r^(-(5/16:ℝ)))*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left comp (by positivity)
    _ = _ := by rw [er];unfold outerSmallConstant;ring

end
end KiwiLean.R404.Triangular.Pivotal

