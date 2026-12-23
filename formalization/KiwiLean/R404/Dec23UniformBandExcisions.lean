import KiwiLean.R404.Dec23AreaPhysicalArms
import KiwiLean.R404.Dec23AreaApertureIndex
import KiwiLean.R404.Dec23TrimmedBandMoments

/-! Compact nearcritical moving bands reduce to finite-domain ordinary
occupations. Even above criticality the discarded outer radius pays only
for finite escaping clusters. The microscopic price is a genuine clipped
lattice first moment at the *current* bias. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

theorem uniform_band_cutoff_price {Λ:ℝ} (arms:UniformCardinalityArms Λ) (escape:UniformFiniteEscape):
    ∃err:ℕ→ℝ, Tendsto err atTop (𝓝 0) ∧ ∀h:ℕ,0<h→∀β A:ℝ,0<β→β≤1/(8*(h:ℝ))→(h:ℝ)≤A→
    ∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1, |leadingArgument n p|≤Λ → ∀k len:ℕ,n≤k→k+len≤2*n→
      let m:=⌈A*volumeRadius n⌉₊
      let t:=⌊β*volumeRadius n⌋₊
      (n:ℝ)^(5/91:ℝ)*|(siteLaw p).real (volumeCardinalInterval k len)-
        (siteLaw p).real (trimmedMacroMass n m t k (k+len))|≤err h:=by
  obtain ⟨K,Kp,arm⟩:=arms
  obtain ⟨C,C0,far⟩:=escape
  let B:=microscopicMomentCost K 1
  let e:=volumeExponent-armExponent
  let err:=fun h:ℕ=>C*(h:ℝ)^(-armExponent)+B*(h:ℝ)^(-e)
  have ep:0<e:=by norm_num [e,volumeExponent,armExponent]
  have zero:Tendsto err atTop (𝓝 0):=by
    simpa only [err,mul_zero,add_zero] using (((tendsto_rpow_neg_atTop (by norm_num [armExponent]:0<armExponent)).comp tendsto_natCast_atTop_atTop).const_mul C).add (((tendsto_rpow_neg_atTop ep).comp tendsto_natCast_atTop_atTop).const_mul B)
  refine ⟨err,zero,?_⟩
  intro h hp β A bp bs Alo
  have hr:0<(h:ℝ):=by exact_mod_cast hp
  have h1:1≤(h:ℝ):=by exact_mod_cast hp
  have Ap:0<A:=hr.trans_le Alo
  let m:=fun n:ℕ=>⌈A*volumeRadius n⌉₊
  let t:=fun n:ℕ=>⌊β*volumeRadius n⌋₊
  filter_upwards [area_aperture_window hp bp bs Alo,arm,eventually_gt_atTop (0:ℕ)] with n ⟨mp,tp,_cover,_scale,small⟩ law np p gap k len nk top
  let z:ℝ:=(n:ℝ)^(5/91:ℝ)
  let P: Set Config→ℝ:=(siteLaw p).real
  let S:=trimmedMacroMass n (m n) (t n) k (k+len)
  let D:=volumeCardinalInterval k len
  let O:=terminalShell clusterRadius (m n:ℝ)
  let U:=dyadicFiniteVolumeBand n∩(fullPlaneArm 0 (3*t n))ᶜ
  have z0:0≤z:=Real.rpow_nonneg (Nat.cast_nonneg _) _
  have sub:S⊆D:=fun _ hw=>hw.1
  have prices:D⊆S∪(O∪U):=by
    intro ω hw
    have d:ω∈dyadicFiniteVolumeBand n:=
      ⟨(show (n:ℕ∞)≤k by exact_mod_cast nk).trans hw.1,hw.2.trans_le (by exact_mod_cast top)⟩
    by_cases large:ω∈fullPlaneArm 0 (m n)
    · right;left
      rw [origin_fullPlaneArm_eq_radius mp] at large
      refine ⟨by simpa only [ENNReal.ofReal_natCast] using large,?_⟩
      exact (finite_radius_iff_finite_volume ω).mpr (ne_top_of_lt (hw.2.trans_le le_top))
    · by_cases visible:ω∈fullPlaneArm 0 (3*t n)
      · exact Or.inl ⟨hw,⟨d,large⟩,visible⟩
      · exact Or.inr (Or.inr ⟨d,visible⟩)
  have ordered:P S≤P D:=measureReal_mono sub (measure_ne_top _ _)
  have loss:P D≤P S+(P O+P U):=
    (measureReal_mono prices (measure_ne_top _ _)).trans ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
  have rp:=volumeRadius_pos np
  have out:z*P O≤C*(h:ℝ)^(-armExponent):=by
    have low:(h:ℝ)*volumeRadius n≤(m n:ℝ):=(mul_le_mul_of_nonneg_right Alo rp.le).trans (Nat.le_ceil _)
    have hP: P O≤C*((h:ℝ)*volumeRadius n)^(-armExponent):=(far p _ mp).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hr rp) low (by norm_num [armExponent])) C0)
    calc _ ≤ z*(C*((h:ℝ)*volumeRadius n)^(-armExponent)):=mul_le_mul_of_nonneg_left hP z0
         _ = C*(h:ℝ)^(-armExponent)*(z*(volumeRadius n)^(-armExponent)):=by rw [Real.mul_rpow hr.le rp.le];ring
         _ = _:=by rw [show z*(volumeRadius n)^(-armExponent)=1 from volumeRadius_arm_cancel np,mul_one]
  have sl:((3*t n:ℕ):ℝ)≤volumeRadius n:=small.trans ((mul_le_mul_of_nonneg_right ((div_le_one hr).mpr h1) rp.le).trans_eq (one_mul _))
  have inrad:z*P U≤B*(h:ℝ)^(-e):=by
    have micro:=microscopic_band_power_of_arms p Kp.le (J:=1) (by decide) (one_div_pos.mpr hr) np
       (show 0<3*t n by omega) small (fun L lp Ls=>by
         rw [←origin_fullPlaneArm_eq_radius lp];exact law p gap 0 L lp (Ls.trans sl))
    simpa only [Nat.cast_one,mul_one,one_div,Real.inv_rpow hr.le,←Real.rpow_neg hr.le] using micro
  change z*|P D-P S|≤_
  rw [abs_of_nonneg (sub_nonneg.mpr ordered)]
  calc _ ≤ z*(P O+P U):=mul_le_mul_of_nonneg_left (by linarith only [loss]) z0
       _ = z*P O+z*P U:=mul_add ..
       _ ≤ _:=add_le_add out inrad
#print axioms uniform_band_cutoff_price
end KiwiLean.R404.Triangular.RecordCross
end
