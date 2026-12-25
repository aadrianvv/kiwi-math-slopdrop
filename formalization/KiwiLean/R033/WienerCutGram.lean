import KiwiLean.P4a.MolchanScaling
import KiwiLean.P4b.FBMQuarterLaw
import Mathlib.MeasureTheory.Integral.Prod
/-! Unconditional covariances of the actual unit Brownian primitive and
of the continuously spliced subsegments of two independent primitives. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal unitInterval Topology ProbabilityTheory
abbrev UnitWienerPath:=C(I,ℝ)
def unitWiener (F:FBM (1/2)):Measure UnitWienerPath:=F.μ.map (F.block 1)
instance (F:FBM (1/2)):IsGaussian (unitWiener F):=(F.block_law 1).isGaussian_map

def wEval (x:I)(z:UnitWienerPath):ℝ:=z x

theorem wEval_meas (x:I):Measurable (wEval x):=ContinuousMap.measurable_eval _
theorem wEval_L2 (F:FBM (1/2))(x:I):MemLp (wEval x) 2 (unitWiener F):=
  ((IsGaussian.hasGaussianLaw_id (μ:=unitWiener F)).map_fun (ContinuousMap.evalCLM ℝ x)).memLp_two

theorem wEval_mean (F:FBM (1/2))(x:I):(∫z,wEval x z ∂unitWiener F)=0:=by
  rw [unitWiener,integral_map (F.block_measurable 1).aemeasurable (wEval_meas x).aestronglyMeasurable]
  exact F.centered _
theorem wEval_cov (F:FBM (1/2))(x y:I):cov[wEval x,wEval y;unitWiener F]=min (x:ℝ) (y:ℝ):=by
  rw [unitWiener,covariance_map_fun (wEval_meas x).aestronglyMeasurable (wEval_meas y).aestronglyMeasurable (F.block_measurable 1).aemeasurable]
  change cov[F.B (1*x.val),F.B (1*y.val);F.μ]=_
  simp only [one_mul,covariance,F.centered,sub_zero]
  rcases le_total (x:ℝ) (y:ℝ) with xy|yx
  · rw [min_eq_left xy];exact F.brownian_second x.property.1 xy
  · rw [min_eq_right yx];simp_rw [mul_comm (F.B x.val _)];exact F.brownian_second y.property.1 yx

theorem prod_sum_cov {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (P:Measure X)(Q:Measure Y)[IsProbabilityMeasure P][IsProbabilityMeasure Q]
    {f h:X→ℝ}{g k:Y→ℝ}(a:MemLp f 2 P)(b:MemLp g 2 Q)(c:MemLp h 2 P)(d:MemLp k 2 Q):
    cov[fun v=>f v.1+g v.2,fun v=>h v.1+k v.2;P.prod Q]=cov[f,h;P]+cov[g,k;Q]:=by
  have E:cov[fun v=>f v.1,fun v=>h v.1;P.prod Q]=cov[f,h;P]:=by
    have hc:=covariance_map_fun (μ:=P.prod Q) (X:=f) (Y:=h) (by simpa using a.aestronglyMeasurable) (by simpa using c.aestronglyMeasurable) measurable_fst.aemeasurable
    simpa using hc.symm
  have E':cov[fun v=>g v.2,fun v=>k v.2;P.prod Q]=cov[g,k;Q]:=by
    have hc:=covariance_map_fun (μ:=P.prod Q) (X:=g) (Y:=k) (by simpa using b.aestronglyMeasurable) (by simpa using d.aestronglyMeasurable) measurable_snd.aemeasurable
    simpa using hc.symm
  have op:cov[fun v=>g v.2,fun v=>h v.1;P.prod Q]=0:=(covariance_comm ..).trans (covariance_fst_snd_prod c b)
  change cov[(fun p:X×Y=>f p.1)+(fun p=>g p.2),(fun p=>h p.1)+(fun p=>k p.2);P.prod Q]=_
  rw [covariance_add_left (a.comp_fst Q) (b.comp_snd P) ((c.comp_fst Q).add (d.comp_snd P)),
    covariance_add_right (a.comp_fst Q) (c.comp_fst Q) (d.comp_snd P),
    covariance_add_right (b.comp_snd P) (c.comp_fst Q) (d.comp_snd P),E,E',op,covariance_fst_snd_prod a d,zero_add,add_zero]
#print axioms wEval_cov
#print axioms prod_sum_cov
end KiwiLean.R033
