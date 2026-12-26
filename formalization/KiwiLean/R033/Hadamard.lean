import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Constructions.Pi
/-! Genuine joint law of the two sign-increment vectors. Starting with
independent iid normals for the even and odd sites, their sum and
difference are independent Brownian increments, each of variance two. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal MeasureTheory ProbabilityTheory

def hadamard (z:ℝ×ℝ):ℝ×ℝ:=(z.1+z.2,z.1-z.2)
theorem gaussian_hadamard:
    MeasurePreserving hadamard ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 2).prod (gaussianReal 0 2)):=by
  let G:=gaussianReal 0 1
  let P:=G.prod G
  let X:ℝ×ℝ→ℝ:=Prod.fst
  let Y:ℝ×ℝ→ℝ:=Prod.snd
  have x:MeasurePreserving X P G:=measurePreserving_fst
  have y:MeasurePreserving Y P G:=measurePreserving_snd
  have ind:IndepFun X Y P:=indepFun_prod measurable_id measurable_id
  have negY:HasLaw (-Y) G P:=by simpa only [neg_zero] using gaussianReal_neg y.hasLaw
  have indN:IndepFun X (-Y) P:=ind.comp measurable_id measurable_neg
  have addL:HasLaw (X+Y) (gaussianReal 0 2) P:=by
    refine ⟨x.measurable.aemeasurable.add y.measurable.aemeasurable,?_⟩
    convert gaussianReal_add_gaussianReal_of_indepFun ind x.hasLaw y.hasLaw using 1;norm_num
  have subL:HasLaw (X-Y) (gaussianReal 0 2) P:=by
    refine ⟨x.measurable.aemeasurable.sub y.measurable.aemeasurable,?_⟩
    rw [sub_eq_add_neg]
    convert gaussianReal_add_gaussianReal_of_indepFun indN x.hasLaw negY using 1;norm_num
  let L:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let R:=ContinuousLinearMap.snd ℝ ℝ ℝ
  let T:ℝ×ℝ→L[ℝ]ℝ×ℝ:=(L+R).prod (L-R)
  have J:HasGaussianLaw (fun w:ℝ×ℝ=>((X+Y) w,(X-Y) w)) P:=
    (IsGaussian.hasGaussianLaw_id (μ:=P)).map_of_measurable T T.measurable
  have x2:=x.hasLaw.hasGaussianLaw.memLp_two
  have y2:=y.hasLaw.hasGaussianLaw.memLp_two
  have vx:Var[X;P]=1:=(x.variance_fun_comp (f:=fun a:ℝ=>a) measurable_id.aemeasurable).trans variance_fun_id_gaussianReal
  have vy:Var[Y;P]=1:=(y.variance_fun_comp (f:=fun a:ℝ=>a) measurable_id.aemeasurable).trans variance_fun_id_gaussianReal
  have c:cov[X+Y,X-Y;P]=0:=by
    rw [covariance_add_left x2 y2 (x2.sub y2),covariance_sub_right x2 x2 y2,covariance_sub_right y2 x2 y2,
       covariance_self x.measurable.aemeasurable,covariance_self y.measurable.aemeasurable,vx,vy,covariance_comm Y X]
    ring
  have M:Measurable hadamard:=(measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)
  exact ⟨M,((J.indepFun_of_covariance_eq_zero c).hasLaw_prod addL subL).map_eq⟩

def hadamardArray (n:ℕ)(v:(Fin n→ℝ)×(Fin n→ℝ)):(Fin n→ℝ)×(Fin n→ℝ):=
  ((fun i=>v.1 i+v.2 i),(fun i=>v.1 i-v.2 i))
theorem gaussian_hadamard_array (n:ℕ):
    let G:=Measure.pi fun _:Fin n=>gaussianReal 0 1
    let H:=Measure.pi fun _:Fin n=>gaussianReal 0 2
    MeasurePreserving (hadamardArray n) (G.prod G) (H.prod H):=by
  let g:=gaussianReal 0 1
  let h:=gaussianReal 0 2
  let e:=MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have u:=measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _=>g) (fun _=>g)
  have v:=measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _=>h) (fun _=>h)
  have s:=measurePreserving_pi (fun _:Fin n=>g.prod g) (fun _:Fin n=>h.prod h) (fun _=>gaussian_hadamard)
  exact v.comp (s.comp (u.symm e))
#print axioms gaussian_hadamard
#print axioms gaussian_hadamard_array
end KiwiLean.R033
