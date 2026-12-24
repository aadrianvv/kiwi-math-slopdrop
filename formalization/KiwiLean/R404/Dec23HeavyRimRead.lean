import KiwiLean.R404.Dec23VolumeReadCore
import KiwiLean.R404.Dec23HeavyRimEscape

/-! A genuinely compactly supported volume observable ignores the
supercritical giant, even when its visible finite portion is nonempty.
The probability estimate for honest Bernoulli heavy rims therefore
gives a multiplicative full-versus-clipped observable bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.VolumeRead
open Set Filter Real MeasureTheory HeavyRim KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology Classical

theorem floor_lattice_box {L:ℝ}(L0:0≤L):latticeBox L=boxAround 0 ⌊L⌋₊:=by
  ext x
  change (siteRadius x:ℝ)≤L ↔ latticeDist 0 x≤⌊L⌋₊
  rw [latticeDist,sub_zero,Nat.le_floor_iff L0]

theorem full_code (f:VolumeRead)(w:Config)(V:ℝ):
    fullStatistic (fun n=>f.test ((n:ℝ)/V)) w=f.test (finiteVolumeValue V w):=by
  by_cases fin:(originCluster w).Finite
  · rw [fullStatistic,ite_eq_left fin]
    rfl
  · rw [fullStatistic,ite_eq_right fin]
    have none:(originCluster w).encard=⊤:=Set.encard_eq_top_iff.mpr fin
    simp only [finiteVolumeValue,clusterVolume,none,ENat.toNat_top,Nat.cast_zero,zero_div,f.off 0 zero_le_one]

theorem crop_code (f:VolumeRead)(w:Config){R:ℝ}(rp:0<R)(K:ℝ):
    boxStatistic (fun n=>f.test ((n:ℝ)/R^volumeExponent)) ⌊euclideanCutoffBoxScale K*R⌋₊ w=
    f.test (clippedSiteVolume R K w):=by
  have pos:0≤euclideanCutoffBoxScale K*R:=mul_nonneg (zero_le_one.trans (le_max_left _ _)) rp.le
  rw [clippedSiteVolume,truncatedVolume,floor_lattice_box pos]
  rfl

theorem full_visible_heavy {k q:ℝ}
    (cut:∀p:Icc (0:ℝ) 1,∀ t n N s:ℕ,20≤t→s≤32*t→640*stride t n≤N→
      ∀ g:ℕ→ℝ,(∀a:ℕ,reservoirCoreThreshold k (8*t)≤a→ g a=0)→
      (siteLaw p).real {w|fullStatistic g w≠boxStatistic g N w}≤(siteLaw p).real (fullPlaneArm 0 s)*(1-q)^n)
    (f:VolumeRead){Z:ℝ}(support:∀x:ℝ,Z≤x→f.test x=0)(p:Icc (0:ℝ) 1)
    {R K:ℝ}(rp:0<R){t n s:ℕ}(tw:20≤t)(arm:s≤32*t)
    (room:640*stride t n≤⌊euclideanCutoffBoxScale K*R⌋₊)
    (band:Z*R^volumeExponent≤(reservoirCoreThreshold k (8*t):ℝ)):
    |f.full p R-f.visible p R K|≤(R^armExponent*(siteLaw p).real (fullPlaneArm 0 s))*(1-q)^n:=by
  let V:=R^volumeExponent
  let g:=fun w=>f.test (finiteVolumeValue V w)
  let h:=fun w=>f.test (clippedSiteVolume R K w)
  let μ:=siteLaw p
  let E:Set Config:={w|g w≠h w}
  have gm:Measurable g:=f.continuous.measurable.comp (finiteVolumeValue_measurable _)
  have hm:Measurable h:=f.continuous.measurable.comp (clippedSiteVolume_measurable ..)
  have mE:MeasurableSet E:=(measurableSet_eq_fun gm hm).compl
  have ig:Integrable g μ:=f.integrable_test _ (finiteVolumeValue_measurable _) p
  have ih:Integrable h μ:=f.integrable_test _ (clippedSiteVolume_measurable R K) p
  let ind:=E.indicator fun _=>(1:ℝ)
  have bound (w:Config):|g w-h w|≤ ind w:=by
    by_cases dif:w∈E
    · change |_ - _|≤E.indicator (fun _=>(1:ℝ)) w
      rw [Set.indicator_of_mem dif]
      exact abs_le.mpr ⟨by linarith only [(f.unit (finiteVolumeValue V w)).1,(f.unit (clippedSiteVolume R K w)).2],
        by linarith only [(f.unit (finiteVolumeValue V w)).2,(f.unit (clippedSiteVolume R K w)).1]⟩
    · have eq:g w=h w:=not_not.mp dif
      dsimp only [ind]
      rw [Set.indicator_of_notMem dif,eq,sub_self,abs_zero]
  have sub:|(∫w,g w ∂μ)-(∫w,h w ∂μ)|≤μ.real E:=by
    rw [←integral_sub ig ih,←integral_indicator_one mE]
    exact abs_integral_le_integral_abs.trans (integral_mono (ig.sub ih).abs ((integrable_const 1).indicator mE) bound)
  let cap:=fun n:ℕ=>f.test ((n:ℝ)/V)
  have pay:=cut p t n _ s tw arm room cap (fun a ha=>support _ ((le_div_iff₀ (Real.rpow_pos_of_pos rp _)).mpr (band.trans (Nat.cast_le.mpr ha))))
  have Eeq:E={w|fullStatistic cap w≠boxStatistic cap ⌊euclideanCutoffBoxScale K*R⌋₊ w}:=by
    ext w
    change (g w≠h w) ↔ (fullStatistic cap w ≠ boxStatistic cap ⌊euclideanCutoffBoxScale K*R⌋₊ w)
    dsimp only [cap,V,g,h]
    rw [full_code,crop_code _ _ rp]
  rw [←Eeq] at pay
  change |R^armExponent*(∫w,g w ∂μ)-R^armExponent*(∫w,h w ∂μ)|≤_
  rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub.trans pay) (Real.rpow_nonneg rp.le _)

#print axioms full_visible_heavy
end KiwiLean.R404.Triangular.RecordCross.VolumeRead
