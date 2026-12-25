import KiwiLean.R007.ExactPhysicalRegressionGram
import KiwiLean.R007.ExactMacroLoadGram
import Mathlib.MeasureTheory.Function.L2Space
/-! Compute the full residual covariance matrix of an arbitrary
finite list of late, exactly pinned, two-wing Gibbs observables. It
is a sum of two true physical Gram matrices, hence positive
semidefinite even when the pinned records satisfy linear identities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped Topology RealInnerProductSpace Matrix Interval

abbrev RecordSpace (j:ℕ):=EuclideanSpace ℝ (Fin j)
def crossRecord {j:ℕ}(a b:ℝ)(F G:ℝ→RecordSpace j):RecordSpace j:=
  ∫y in a..b,(y*lowerClipDensity a y) • (F y+G y)

theorem cross_projection {j:ℕ}{a b:ℝ}(ap:0<a)(ab:a≤b)(F G:ℝ→RecordSpace j)
    (fc:Continuous F)(gc:Continuous G)(t:RecordSpace j):
    ⟪crossRecord a b F G,t⟫=crossCoeff a b (fun x=>⟪F x,t⟫) (fun x=>⟪G x,t⟫):=by
  let H:=fun y:ℝ=>(y*lowerClipDensity a y) • (F y+G y)
  have hc:Continuous H:=(continuous_id.mul (clip_density_continuous ap)).smul (fc.add gc)
  have hI:IntegrableOn H (Ioc a b):=(intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp (hc.intervalIntegrable _ _)
  rw [real_inner_comm,crossRecord,intervalIntegral.integral_of_le ab,←integral_inner hI]
  rw[crossCoeff,intervalIntegral.integral_of_le ab]
  apply integral_congr_ae;filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with y hy
  dsimp only [H];rw [real_inner_smul_right,inner_add_right]
  unfold lowerClipDensity;rw [max_eq_right hy.1.le,real_inner_comm t (F y),real_inner_comm t (G y)]
  ring

def residualLoad {j:ℕ}(A:ℝ)(v:RecordSpace j)(F:ℝ→RecordSpace j):ℝ→RecordSpace j:=fun x=>F x-(x/A)•v

theorem residualLoad_cont {j:ℕ}(A:ℝ)(v:RecordSpace j)(F:ℝ→RecordSpace j)(fc:Continuous F):
    Continuous (residualLoad A v F):=fc.sub ((continuous_id.div_const A).smul continuous_const)

def conditionalMatrix {j:ℕ}(a b:ℝ)(F G:ℝ→RecordSpace j):Matrix (Fin j) (Fin j) ℝ:=
  loadGram a b (residualLoad (areaCoeff a b) (crossRecord a b F G) F)+
  loadGram a b (residualLoad (areaCoeff a b) (crossRecord a b F G) G)

theorem conditionalMatrix_psd {j:ℕ}{a b:ℝ}(ap:0<a)(ab:a≤b)(F G:ℝ→RecordSpace j)(fc:Continuous F)(gc:Continuous G):
    (conditionalMatrix a b F G).PosSemidef:=
  (loadGram_psd ap ab _ (residualLoad_cont _ _ F fc)).add (loadGram_psd ap ab _ (residualLoad_cont _ _ G gc))

theorem conditionalMatrix_projection {j:ℕ}{a b:ℝ}(ap:0<a)(ab:a<b)(F G:ℝ→RecordSpace j)
    (fc:Continuous F)(gc:Continuous G)(t:RecordSpace j):
    let f:=fun x=>⟪F x,t⟫;let g:=fun x=>⟪G x,t⟫
    t ⬝ᵥ conditionalMatrix a b F G *ᵥ t=
      markCoeff a b f g-(crossCoeff a b f g)^2/areaCoeff a b:=by
  intro f g
  let A:=areaCoeff a b;let H:=crossRecord a b F G;let B:=crossCoeff a b f g
  have P:⟪H,t⟫=B:=cross_projection ap ab.le F G fc gc t
  have D(X:ℝ→RecordSpace j)(x:ℝ):⟪residualLoad A H X x,t⟫=⟪X x,t⟫+(-B/A)*x:=by
    simp only [residualLoad,inner_sub_left,real_inner_smul_left,P];ring
  have Gram:=physical_coefficient_gram ap ab.le f g (fc.inner continuous_const) (gc.inner continuous_const) (-B/A)
  rw [conditionalMatrix,Matrix.add_mulVec,dotProduct_add,←loadGram_quadratic ap ab.le _ (residualLoad_cont _ _ F fc),
      ←loadGram_quadratic ap ab.le _ (residualLoad_cont _ _ G gc)]
  change (∫x in a..b,⟪residualLoad A H F x,t⟫^2*wingDensity x)+(∫x in a..b,⟪residualLoad A H G x,t⟫^2*wingDensity x)=_
  simp_rw [D]
  rw [Gram];change A*(-B/A)^2+2*B*(-B/A)+_=_
  have nonzero:A≠0:=(areaCoeff_pos ap ab).ne'
  change A*(-B/A)^2+2*B*(-B/A)+markCoeff a b f g=markCoeff a b f g-B^2/A
  field_simp;ring

#print axioms conditionalMatrix_psd
#print axioms conditionalMatrix_projection
end KiwiLean.R007.BlockFourier.MacroBridge
