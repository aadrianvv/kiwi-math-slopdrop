import KiwiLean.R007.LogCellPair
import KiwiLean.R007.PhysicalCellVector
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
/-! Change of independent channels from the difference/sum white sheets
to both original wing vectors. This proves their JOINT product law before
monitoring, rather than only their two individual Gaussian marginals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open ProbabilityTheory MeasureTheory Filter Set Real KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def leftWing (z:ℝ×ℝ) := (z.2-z.1)/√2
def rightWing (z:ℝ×ℝ) := (z.2+z.1)/√2

theorem scalar_mixed_pair (v:ℝ≥0):
    let G:=gaussianReal 0 v
    MeasurePreserving (fun z=>(leftWing z,rightWing z)) (G.prod G) (G.prod G):=by
  intro G
  let Q:=G.prod G
  have negG:MeasurePreserving (fun x:ℝ=>-x) G G:=
    ⟨by fun_prop,by simpa only [neg_zero] using gaussianReal_map_neg (μ:=0) (v:=v)⟩
  have df:MeasurePreserving leftWing Q G:=difference_normal v
  have sm:MeasurePreserving rightWing Q G:=by
    convert df.comp (negG.prod (MeasurePreserving.id G)) using 1
    funext z; change (z.2+z.1)/√2=(z.2- -z.1)/√2;ring
  have mf:Measurable leftWing:=df.measurable
  have ms:Measurable rightWing:=sm.measurable
  let f : (ℝ×ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ ℝ
  let g : (ℝ×ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.snd ℝ ℝ ℝ
  let L:=(((√2)⁻¹:ℝ) • (g-f)).prod (((√2)⁻¹:ℝ) • (g+f))
  have raw:HasGaussianLaw id Q:=IsGaussian.hasGaussianLaw_id
  have pair:HasGaussianLaw (fun z=>(leftWing z,rightWing z)) Q:=by
    convert raw.map_fun L using 1
    funext z; apply Prod.ext <;> simp [L,f,g,leftWing,rightWing,div_eq_mul_inv,mul_comm,add_mul]
  have swap:Q.map Prod.swap=Q:=Measure.prod_swap
  have rev:leftWing ∘ Prod.swap = -leftWing:=by
    funext z;change (z.1-z.2)/√2= -((z.2-z.1)/√2);ring
  have same:rightWing ∘ Prod.swap=rightWing:=by
    funext z;change (z.1+z.2)/√2=(z.2+z.1)/√2;rw [add_comm]
  have revCov:=covariance_map (μ:=Q) (Z:=Prod.swap) mf.aestronglyMeasurable ms.aestronglyMeasurable
    measurable_swap.aemeasurable
  rw [swap,rev,same,covariance_neg_left] at revCov
  have indep:=pair.indepFun_of_covariance_eq_zero (by linarith only [revCov])
  exact ⟨mf.prodMk ms,(indep.map_prod_eq_prod_map_map mf.aemeasurable ms.aemeasurable).trans
    (by rw [df.map_eq,sm.map_eq])⟩

def mixedPair {d:ℕ} (p:(Fin d→ℝ)×(Fin d→ℝ)):(Fin d→ℝ)×(Fin d→ℝ):=
  (fun i=>leftWing (p.1 i,p.2 i),fun i=>rightWing (p.1 i,p.2 i))

theorem mixed_cell_pair (v:ℕ→ℝ≥0)(d:ℕ):
    MeasurePreserving mixedPair ((normalCells v d).prod (normalCells v d))
      ((normalCells v d).prod (normalCells v d)):=by
  let G (i:Fin d):=gaussianReal 0 (v i.val)
  have e:=measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) G G
  exact e.comp ((measurePreserving_pi (fun i=>(G i).prod (G i)) (fun i=>(G i).prod (G i))
    (fun i=>scalar_mixed_pair (v i.val))).comp e.symm)
#print axioms scalar_mixed_pair
#print axioms mixed_cell_pair
end KiwiLean.R007.Gaussian
