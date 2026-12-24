import KiwiLean.R404.Dec23LeadingBias
import KiwiLean.R404.FlooredVolumeGrid
import KiwiLean.R404.Dec23VolumeRadius
import KiwiLean.R404.Dec23UniformLocalUpperCore
import KiwiLean.R404.Dec23SmoothGridValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Ordinary physical local finite-difference **bounds**, along one signed
ray at a time, already force smoothness of the leading Stauffer function
away from the origin. No derivative convergence in the homogeneous
parameter is imported or asserted. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped Topology ContDiff

def rayM (i:ℕ):ℝ:=((i+1:ℕ):ℝ)
def rayC (i:ℕ):ℝ:=(rayM i)^(5/91:ℝ)
def rayP (x:ℝ) (i:ℕ):Icc (0:ℝ) 1:=leadingBias (i+1) x
def rayQ (x:ℝ) (i:ℕ):ℕ→ℝ:=fullVolumeMass (rayP x i)
def rayVolume (F:ℝ→ℝ)(s y:ℝ):ℝ:=y^(-(96/91:ℝ))*F (s*y^(36/91:ℝ))

theorem rayM_pos (i:ℕ):0<rayM i:=Nat.cast_pos.mpr (Nat.succ_pos _)
theorem rayM_grow:Tendsto rayM atTop atTop:=tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
theorem rayP_eventual (s:ℝ):∀ᶠ i:ℕ in atTop,(rayP s i:ℝ)-1/2=s*(rayM i)^(-(36/91:ℝ)):=by
  have z:Tendsto (fun i=>(rayM i)^(-(36/91:ℝ))) atTop (𝓝 0):=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<36/91)).comp rayM_grow
  have h:=z.const_mul s
  have H:Tendsto (fun i=>1/2+s*(rayM i)^(-(36/91:ℝ))) atTop (𝓝 (1/2)):=by simpa only [mul_zero,add_zero] using h.const_add (1/2)
  filter_upwards [H.eventually (Ioo_mem_nhds (by norm_num:(0:ℝ)<1/2) (by norm_num:(1/2:ℝ)<1))] with i hi
  change (leadingBias (i+1) s:ℝ)-1/2=s*((i+1:ℕ):ℝ)^(-(36/91:ℝ))
  rw [leadingBias_eq (Ioo_subset_Icc_self hi),add_sub_cancel_left]

theorem ray_nodal_bound (s:ℝ){a b:ℝ}
    (upper:∀j:ℕ,UniformLocalUpper |s| j a):WindowNodalBounds a b rayM rayC (rayQ s):=by
  apply windowNodalBounds_of_eventually
  intro j
  obtain ⟨B,B0,H⟩:=upper j
  refine ⟨B,B0,?_⟩
  filter_upwards [(volumeRadius_tendsto.comp (tendsto_add_atTop_nat 1)).eventually H,rayP_eventual s] with i h val k lo _
  let R:=volumeRadius (i+1)
  have size:R^volumeExponent=rayM i:=by
    change ((rayM i)^(1/volumeExponent))^volumeExponent=_
    rw [←Real.rpow_mul (rayM_pos i).le,div_mul_cancel₀ _ (by norm_num [volumeExponent]),Real.rpow_one]
  have param:R^(-(3/4:ℝ))=(rayM i)^(-(36/91:ℝ)):=by
    change ((rayM i)^(1/volumeExponent))^(-(3/4:ℝ))=_
    rw [←Real.rpow_mul (rayM_pos i).le];norm_num [volumeExponent]
  have near:|(rayP s i:ℝ)-(critical:ℝ)|≤|s| *R^(-(3/4:ℝ)):=by
    change |(rayP s i:ℝ)-1/2|≤_
    rw [val,abs_mul,abs_of_nonneg (Real.rpow_nonneg (rayM_pos i).le _),param]
  have H':=h (rayP s i) near k (by change ⌊R^volumeExponent*a⌋₊≤k;rwa [size])
  have scale:R^(armExponent+volumeExponent*(1+(j:ℝ)))=rayC i*(rayM i)^(j+1):=by
    change ((rayM i)^(1/volumeExponent))^(armExponent+volumeExponent*(1+(j:ℝ)))=(rayM i)^(5/91:ℝ)*(rayM i)^(j+1)
    rw [←Real.rpow_mul (rayM_pos i).le,←Real.rpow_natCast,←Real.rpow_add (rayM_pos i)]
    congr 1;push_cast;norm_num [armExponent,volumeExponent];ring
  change R^(armExponent+volumeExponent*(1+(j:ℝ)))*|diff j (rayQ s i) k|≤B at H'
  rw [scale] at H'
  change |(rayC i*(rayM i)^(j+1))*diff j (rayQ s i) k|≤B
  have nn:0≤rayC i*(rayM i)^(j+1):=mul_nonneg (Real.rpow_nonneg (rayM_pos i).le _) (pow_nonneg (rayM_pos i).le _)
  rw [abs_mul,abs_of_nonneg nn];exact H'

theorem ray_pointwise {F:ℝ→ℝ} (paths:∀x:ℝ,∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop→
      Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x)→Tendsto (fun n=>leadingAtom (m n) (p n)) atTop (𝓝 (F x)))
    (s:ℝ){y:ℝ}(yp:0<y):
    Tendsto (fun i=>scaled (rayM i) (rayC i) 0 (rayQ s i) ⌊rayM i*y⌋₊) atTop (𝓝 (rayVolume F s y)):=by
  let k:=fun i=>⌊rayM i*y⌋₊
  have kg:Tendsto k atTop atTop:=tendsto_nat_floor_atTop.comp (rayM_grow.atTop_mul_const yp)
  have ratio:Tendsto (fun i=>(k i:ℝ)/rayM i) atTop (𝓝 y):=floor_grid_tendsto rayM_pos rayM_grow yp.le
  have arg:Tendsto (fun i=>leadingArgument (k i) (rayP s i)) atTop (𝓝 (s*y^(36/91:ℝ))):=by
    apply ((ratio.rpow_const (p:=36/91) (Or.inl yp.ne')).const_mul s).congr'
    filter_upwards [rayP_eventual s] with i eq
    rw [leadingArgument,eq,Real.div_rpow (Nat.cast_nonneg _) (rayM_pos i).le,Real.rpow_neg (rayM_pos i).le]
    ring
  have T:=((ratio.rpow_const (p:=-(96/91:ℝ)) (Or.inl yp.ne')).mul (paths _ k (rayP s) kg arg))
  apply T.congr'
  filter_upwards [kg.eventually_gt_atTop 0] with i pos
  have hi:0<(k i:ℝ):=Nat.cast_pos.mpr pos
  have eq:(rayM i)^(96/91:ℝ)=rayC i*(rayM i):=by
    rw [rayC,←Real.rpow_add_one (rayM_pos i).ne'];norm_num
  change ((k i:ℝ)/rayM i)^(-(96/91:ℝ))*((k i:ℝ)^(96/91:ℝ)*fullVolumeMass (rayP s i) (k i))=scaled (rayM i) (rayC i) 0 (rayQ s i) (k i)
  rw [Real.div_rpow hi.le (rayM_pos i).le,Real.rpow_neg hi.le,Real.rpow_neg (rayM_pos i).le]
  simp only [scaled,rayQ,zero_add,pow_one,diff]
  field_simp [(Real.rpow_pos_of_pos hi (96/91:ℝ)).ne',(Real.rpow_pos_of_pos (rayM_pos i) (96/91:ℝ)).ne']
  rw [eq];ring

#print axioms ray_nodal_bound
#print axioms ray_pointwise
end KiwiLean.R404.Triangular.RecordCross
end
