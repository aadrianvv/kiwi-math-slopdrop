import KiwiLean.R033.PathLaw
import KiwiLean.R033.TruncatedCorrelation
import KiwiLean.P4b.GaussianMixture
/-! An actual independent realization of disjoint Kac noise windows:
Gaussian fields from adjoining physical frequency intervals can be put on
a product probability space, and their pointwise sum is the whole
uncut interval's field, even when either side has zero length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
def combinedSample {K J:ℝ→ℝ→ℝ} (L:PathLaw K) (R:PathLaw J) (z:L.Ω×R.Ω) (t:ℝ):ℝ:=
  L.X t z.1+R.X t z.2
theorem combined_grid {K J:ℝ→ℝ→ℝ} (L:PathLaw K) (R:PathLaw J) {ι:Type} [Fintype ι] (t:ι→ℝ):
    Centered ((L.μ.prod R.μ).map (fun z i=>combinedSample L R z (t i))) (fun i j=>K (t i) (t j)+J (t i) (t j)):=by
  let f:=fun w i=>L.X (t i) w
  let g:=fun w i=>R.X (t i) w
  have mf:Measurable f:=Measurable.of_eval (fun i=>L.meas _)
  have mg:Measurable g:=Measurable.of_eval (fun i=>R.meas _)
  have h:Centered (((L.μ.map f).prod (R.μ.map g)).map (combine 1 1))
      (fun i j=>K (t i) (t j)+J (t i) (t j)):=by
    simpa only [one_pow,one_mul] using (L.grid t).mix (R.grid t) 1 1
  rw [Measure.map_prod_map L.μ R.μ mf mg,Measure.map_map (combine (ι:=ι) 1 1).measurable (mf.prodMap mg)] at h
  have he:((combine (ι:=ι) 1 1) ∘ Prod.map f g)=(fun z i=>combinedSample L R z (t i)):=by
    funext z i;simp [Function.comp_apply,combine_apply,combinedSample,f,g]
  rwa [he] at h

def independentWindow {a b c:ℝ} (L:PathLaw (windowKernel a c)) (R:PathLaw (windowKernel c b)):
    PathLaw (windowKernel a b) where
  Ω:=L.Ω×R.Ω
  μ:=L.μ.prod R.μ
  X:=fun t w=>combinedSample L R w t
  meas:=fun t=>(L.meas t).comp measurable_fst |>.add ((R.meas t).comp measurable_snd)
  cont:=fun w=>(L.cont w.1).add (R.cont w.2)
  gaussian:=by
    constructor;intro I
    refine ⟨(Measurable.of_eval (fun i:I=>(L.meas _).comp measurable_fst |>.add ((R.meas _).comp measurable_snd))).aemeasurable,?_⟩
    exact (combined_grid L R fun i:I=>(i:ℝ)).gaussian
  mean:=by
    intro t;unfold combinedSample
    rw [integral_add (((L.gaussian.hasGaussianLaw_eval t).integrable).comp_fst R.μ)
      (((R.gaussian.hasGaussianLaw_eval t).integrable).comp_snd L.μ),integral_fun_fst,integral_fun_snd]
    simp [L.mean,R.mean]
  covar:=by
    intro s t
    let u:=fun j:Bool=>if j then s else t
    let f:=fun (w:L.Ω×R.Ω) (j:Bool)=>combinedSample L R w (u j)
    have mf:Measurable f:=Measurable.of_eval (fun j=>(L.meas _).comp measurable_fst |>.add ((R.meas _).comp measurable_snd))
    have h:cov[fun z:Bool→ℝ=>z true,fun z:Bool→ℝ=>z false;(L.μ.prod R.μ).map f]=_ :=
      (combined_grid L R u).covar true false
    rw [covariance_map_fun (measurable_pi_apply true).aestronglyMeasurable
      (measurable_pi_apply false).aestronglyMeasurable mf.aemeasurable] at h
    change cov[fun w=>combinedSample L R w s,fun w=>combinedSample L R w t; L.μ.prod R.μ] =
      windowKernel a c s t+windowKernel c b s t at h
    rw [h];unfold windowKernel;ring
#print axioms independentWindow
end KiwiLean.R033
