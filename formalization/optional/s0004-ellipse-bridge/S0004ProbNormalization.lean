import S0004ProbScore
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Geometry and scaling of the real uniform-sample score. There is no
Steiner comparison, maximizer or equality assumption in this module. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric Chords
open scoped Topology ENNReal RealInnerProductSpace Pointwise
open KiwiLean.S0004.IID
noncomputable section

/-- Conjugates of the fixed horizontal reflection connect every equal-norm
pair, including antipodes. The auxiliary Householder map sends their unit
difference to the vertical coordinate. -/
lemma chart_reflections_span_sphere (K:PlanBody) (h:∀ (e:Plan≃ₗᵢ[ℝ]Plan),∀p∈K,chartReflect e p∈K)
    {p q:Plan} (hp:p∈K) (heq:‖p‖=‖q‖) : q∈K := by
  by_cases hpq:p=q
  · simpa [←hpq] using hp
  let v:=p-q
  have hn:0<‖v‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  let u:=‖v‖⁻¹ • v
  let w:Plan:=EuclideanSpace.single (1:Fin 2) (1:ℝ)
  have unit:‖u‖=‖w‖:=by simp [u,w,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),hn.ne']
  let e:Plan≃ₗᵢ[ℝ]Plan:=(ℝ∙(u-w))ᗮ.reflection
  have hu:e u=w:=Submodule.reflection_sub unit
  have scale:‖v‖ • u=v:=by simp [u,smul_smul,hn.ne']
  have he:e p-e q=‖v‖ • w:=by rw [←map_sub,←hu,←map_smul]; exact congrArg e scale.symm
  have eqx:(e p) 0=(e q) 0 := by
    have H:=congrArg (fun z:Plan=>z 0) he; apply sub_eq_zero.mp; simpa [w,PiLp.single_apply] using H
  have eqy:(e p) 1-(e q) 1=‖v‖ := by
    have H:=congrArg (fun z:Plan=>z 1) he; simpa [w,PiLp.single_apply] using H
  have H := (coords_norm e p).trans ((congrArg (fun z:ℝ=>z^2) heq).trans (coords_norm e q).symm)
  simp only [coords_apply,eqx] at H
  have product:((e p) 1-(e q) 1)*((e p) 1+(e q) 1)=0 :=by nlinarith only [H]
  have sum:= (mul_eq_zero.mp product).resolve_left (by simpa only [eqy] using hn.ne')
  have R:chartReflect e p=q:=by
    apply (coords e).injective; rw [reflect_cart,coords_apply,coords_apply]
    exact Prod.ext eqx (by linarith)
  exact R ▸ h e p hp

def diskBody (r:ℝ) (hr:0≤r) : PlanBody :=
  ⟨closedBall (0:Plan) r,convex_closedBall _ _,isCompact_closedBall _ _,⟨0,mem_closedBall_self hr⟩⟩

lemma disk_area (r:ℝ) (hr:0≤r) : bodyVolume (diskBody r hr)=Real.pi*r^2 := by
  change (volume (closedBall (0:Plan) r)).toReal=_
  simp [EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_ofReal hr,Real.pi_pos.le,mul_comm]

def sameAreaDisk (K:PlanBody) : PlanBody := diskBody (Real.sqrt (bodyVolume K/Real.pi)) (Real.sqrt_nonneg _)

lemma disk_area_eq (K:PlanBody) : bodyVolume (sameAreaDisk K)=bodyVolume K := by
  have h:0≤bodyVolume K:=ENNReal.toReal_nonneg
  rw [sameAreaDisk,disk_area,Real.sq_sqrt (div_nonneg h Real.pi_pos.le)]; field_simp [Real.pi_ne_zero]

lemma radius_for_area (K:PlanBody) (r:ℝ) (hr:0≤r) (ha:bodyVolume (diskBody r hr)=bodyVolume K) :
    diskBody r hr=sameAreaDisk K := by
  have e: bodyVolume K/Real.pi=r^2 := by rw [←ha,disk_area]; field_simp [Real.pi_ne_zero]
  apply SetLike.ext'; change closedBall (0:Plan) r = closedBall 0 (Real.sqrt (bodyVolume K/Real.pi))
  rw [e,Real.sqrt_sq hr]

def IsAreaEllipse (K:PlanBody) : Prop := ∃P:AffParam, |P.1.det|=1 ∧ affImage P K=sameAreaDisk K

def scaleParam (t:ℝ) : AffParam := (t • ContinuousLinearMap.id ℝ Plan,0)
@[simp] lemma scale_apply (t:ℝ) (p:Plan) : affApply (scaleParam t) p=t • p :=by simp [scaleParam,affApply]
@[simp] lemma scale_det (t:ℝ) : (scaleParam t).1.det=t^2 := by
  change LinearMap.det (t • (LinearMap.id : Plan→ₗ[ℝ]Plan))=_
  simp [LinearMap.det_smul,finrank_euclideanSpace]

lemma scale_image_set (K:PlanBody) (t:ℝ) : (affImage (scaleParam t) K:Set Plan)=t • (K:Set Plan) := by
  change affApply (scaleParam t) '' _ = _; simp only [funext (scale_apply t)];rfl

lemma scale_disk (r t:ℝ) (hr:0≤r) (ht:0<t) : affImage (scaleParam t) (diskBody r hr) = diskBody (t*r) (mul_nonneg ht.le hr) := by
  apply SetLike.ext';rw [scale_image_set]
  ext p;constructor
  · rintro ⟨x,hx,rfl⟩
    change t • x∈closedBall (0:Plan) (t*r)
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) ht.le
  · intro hp
    refine ⟨t⁻¹ • p,?_,by change t • (t⁻¹ • p)=p; rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]⟩
    change t⁻¹ • p∈closedBall (0:Plan) r
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_eq_div]
    apply (div_le_iff₀ ht).mpr; simpa [mul_comm] using mem_closedBall_zero_iff.mp hp

lemma scale_area (t:ℝ) (ht:0≤t) (K:PlanBody) : bodyVolume (affImage (scaleParam t) K)=t^2*bodyVolume K := by
  change volume.real (affImage (scaleParam t) K:Set Plan)=_
  rw [scale_image_set,measureReal_def,Measure.addHaar_smul_of_nonneg _ ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [bodyVolume,measureReal_def,finrank_euclideanSpace]

private lemma scaled_event_set (n:ℕ) (t:ℝ) (ht:0<t) (K:PlanBody) :
    event n ∩ tupleSet (affImage (scaleParam t) K:Set Plan)=t • (event n ∩ tupleSet (n:=n) (K:Set Plan)) := by
  have hne:(scaleParam t).1.det≠0:=by rw [scale_det];positivity
  ext p;constructor
  · rintro ⟨he,hp⟩
    let q : Fin n→Plan:=t⁻¹ • p
    have eq:t • q=p:=by simp [q,smul_smul,ht.ne']
    have heq : affApply (scaleParam t) ∘ q=p:=by simpa [Function.comp_def,Pi.smul_def] using eq
    refine ⟨q,⟨(affine_convexIndependent _ hne q).mp (heq.symm ▸ he),?_⟩,eq⟩
    apply (mem_tupleSet _ _).mpr;intro i
    obtain ⟨v,hv,h⟩:=(mem_tupleSet _ _).mp hp i
    change t⁻¹ • p i∈K; rw [←h,scale_apply,smul_smul,inv_mul_cancel₀ ht.ne',one_smul];exact hv
  · rintro ⟨q,⟨hq,hb⟩,rfl⟩
    refine ⟨?_,(mem_tupleSet _ _).mpr (fun i=>⟨q i,(mem_tupleSet _ _).mp hb i,scale_apply t (q i)⟩)⟩
    simpa [Function.comp_def,Pi.smul_def] using (affine_convexIndependent (scaleParam t) hne q).mpr hq

lemma scaled_mass (n:ℕ) (t:ℝ) (ht:0<t) (K:PlanBody) : polyMass n (affImage (scaleParam t) K)=(t^2)^n*polyMass n K := by
  change volume.real (event n ∩ tupleSet (affImage (scaleParam t) K:Set Plan))=_
  rw [scaled_event_set n t ht K,measureReal_def,Measure.addHaar_smul_of_nonneg _ ht.le,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [←pow_mul]
  congr 1; simp [Module.finrank_pi_fintype,finrank_euclideanSpace,mul_comm]

lemma scaled_score (n:ℕ) (t:ℝ) (ht:0<t) (K:PlanBody) : polyScore n (affImage (scaleParam t) K)=polyScore n K := by
  unfold polyScore; rw [scaled_mass n t ht K,scale_area t ht.le K,mul_pow]
  exact mul_div_mul_left _ _ (by positivity : (t^2)^n≠0)

def unitDisk : PlanBody := diskBody 1 zero_le_one

lemma unit_area : bodyVolume unitDisk=Real.pi := by simp [unitDisk,disk_area]

lemma disk_score_is_unit (n:ℕ) (K:PlanBody) (ha:0<bodyVolume K) : polyScore n (sameAreaDisk K)=polyScore n unitDisk := by
  let r:=Real.sqrt (bodyVolume K/Real.pi)
  have hr:0<r:=Real.sqrt_pos.mpr (div_pos ha Real.pi_pos)
  have e:affImage (scaleParam r) unitDisk=sameAreaDisk K:=by simpa [unitDisk,sameAreaDisk,r] using scale_disk 1 r zero_le_one hr
  rw [←e];exact scaled_score n r hr unitDisk

/-- Affine inverse image of the unit disk by an arbitrary invertible planar
linear part plus translation. This is equivalent to being an affine image,
since the nonsingular affine map has an affine inverse. -/
def IsEllipse (K:PlanBody) : Prop := ∃P:AffParam, P.1.det≠0 ∧ affImage P K=unitDisk

lemma areaEllipse_iff (K:PlanBody) (ha:0<bodyVolume K) : IsAreaEllipse K↔IsEllipse K := by
  constructor
  · rintro ⟨P,hP,hE⟩
    let r:=Real.sqrt (bodyVolume K/Real.pi)
    have hr:0<r:=Real.sqrt_pos.mpr (div_pos ha Real.pi_pos)
    refine ⟨composeParam (scaleParam r⁻¹) P,?_,?_⟩
    · rw [compose_det,scale_det]; apply mul_ne_zero (by positivity);intro h;simp [h] at hP
    · rw [affImage_comp,hE]; change affImage (scaleParam r⁻¹) (diskBody r hr.le)=unitDisk
      simpa [unitDisk,hr.ne'] using scale_disk r r⁻¹ hr.le (inv_pos.mpr hr)
  · rintro ⟨P,hP,hE⟩
    let u:=Real.sqrt |P.1.det|
    have hu:0<u:=Real.sqrt_pos.mpr (abs_pos.mpr hP)
    have hu2:u^2=|P.1.det|:=Real.sq_sqrt (abs_nonneg _)
    let Q:=composeParam (scaleParam u⁻¹) P
    have hQ:|Q.1.det|=1:=by
      rw [show Q=composeParam (scaleParam u⁻¹) P from rfl,compose_det,abs_mul,scale_det,abs_of_nonneg (sq_nonneg _),←hu2,inv_pow,inv_mul_cancel₀ (by positivity : u^2≠0)]
    have hI:affImage Q K=diskBody u⁻¹ (inv_nonneg.mpr hu.le):=by
      rw [show Q=composeParam (scaleParam u⁻¹) P from rfl,affImage_comp,hE]; simpa [unitDisk] using scale_disk 1 u⁻¹ zero_le_one (inv_pos.mpr hu)
    have a:bodyVolume (affImage Q K)=bodyVolume K:=congrArg ENNReal.toReal (affImage_volume hQ K)
    exact ⟨Q,hQ,hI.trans (radius_for_area K u⁻¹ (inv_nonneg.mpr hu.le) (by simpa only [hI] using a))⟩

#print axioms chart_reflections_span_sphere
#print axioms scaled_score
#print axioms disk_score_is_unit
#print axioms areaEllipse_iff
end
end KiwiLean.S0004.Global
