import KiwiLean.R007.ExactMacroActualFDD
/-! The late Gibbs limit is a real Gaussian with the explicit Gram
matrix of its physical cut, slope and area loads. The Gram matrix may
be singular. It is not a hypothesis in the final statement. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped Topology RealInnerProductSpace Matrix Interval

def loadGram {j:ℕ}(a b:ℝ)(F:ℝ→EuclideanSpace ℝ (Fin j)):Matrix (Fin j) (Fin j) ℝ:=
  fun i k=>∫x in a..b,(F x i*F x k)*lowerClipDensity a x

theorem loadGram_quadratic {j:ℕ}{a b:ℝ}(ap:0<a)(ab:a≤b)(F:ℝ→EuclideanSpace ℝ (Fin j))
    (fc:Continuous F)(t:EuclideanSpace ℝ (Fin j)):
    (∫x in a..b,⟪F x,t⟫^2*wingDensity x)=t ⬝ᵥ loadGram a b F *ᵥ t:=by
  let H:=lowerClipDensity a
  have E(x:ℝ):⟪F x,t⟫=∑i,F x i*t i:=by simp only[PiLp.inner_apply,Real.inner_apply]
  let J(i k:Fin j)(x:ℝ):ℝ:=(t i*t k)*((F x i*F x k)*H x)
  have cont(i k:Fin j):Continuous (J i k):=by
    unfold J
    have I:Continuous (fun x=>F x i):=(PiLp.continuous_apply 2 _ i).comp fc
    have K:Continuous (fun x=>F x k):=(PiLp.continuous_apply 2 _ k).comp fc
    exact continuous_const.mul ((I.mul K).mul (clip_density_continuous ap))
  have eq:(∫x in a..b,⟪F x,t⟫^2*wingDensity x)=(∫x in a..b,∑i,∑k,J i k x):=by
    apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_le ab] at hx
    have hx':H x=wingDensity x:=by dsimp[H,lowerClipDensity];rw[max_eq_right hx.1]
    change ⟪F x,t⟫^2*wingDensity x=∑i,∑k,J i k x
    rw [E,pow_two,Finset.sum_mul,Finset.sum_mul]
    apply sum_congr rfl;intro i _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl;intro k _;dsimp only [J];rw[hx'];ring
  rw [eq,intervalIntegral.integral_finsetSum (fun i _=>(continuous_finsetSum _ (fun k _=>cont i k)).intervalIntegrable _ _)]
  change (∑i,∫x in a..b,∑k,J i k x)=∑i,t i*(∑k,loadGram a b F i k*t k)
  apply sum_congr rfl;intro i _
  rw [intervalIntegral.integral_finsetSum (fun k _=>(cont i k).intervalIntegrable _ _),Finset.mul_sum]
  apply sum_congr rfl;intro k _
  dsimp only[J,loadGram,H]
  rw[intervalIntegral.integral_const_mul];ring

theorem loadGram_psd {j:ℕ}{a b:ℝ}(ap:0<a)(ab:a≤b)(F:ℝ→EuclideanSpace ℝ (Fin j))
    (fc:Continuous F):(loadGram a b F).PosSemidef:=by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i k;change star (∫x in a..b,(F x k*F x i)*_)=_
    simp only[star_trivial]
    unfold loadGram
    apply intervalIntegral.integral_congr;intro x _
    dsimp;ring
  · intro x
    simp only[star_trivial]
    let t:EuclideanSpace ℝ (Fin j):=WithLp.toLp 2 x
    change 0≤t ⬝ᵥ loadGram a b F *ᵥ t
    rw [←loadGram_quadratic ap ab F fc t]
    apply intervalIntegral.integral_nonneg_of_forall ab
    intro u;unfold wingDensity;positivity

theorem exact_late_joint_limit {j:ℕ}{a b:ℝ}(ap:0<a)(M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (L w:ℕ→ℕ)(left:Tendsto (fun n=>knot (M n) (L n) 0) atTop (𝓝 a))
    (right:Tendsto (fun n=>knot (M n) (L n) (w n)) atTop (𝓝 b))(ab:a≤b)
    (F:ℝ→EuclideanSpace ℝ (Fin j))(fc:Continuous F):
    TendstoInDistribution (fun n=>vectorRecord (@rawRates (w n) (M n) (P n) (L n)) (loadRow (M n) (L n) F))
      atTop id (fun n=>blockLaw (@rawRates (w n) (M n) (P n) (L n))) (multivariateGaussian 0 (loadGram a b F)):=by
  obtain ⟨x,hx,maximal⟩:=isCompact_Icc.exists_isMaxOn (show (Icc 0 (b+1)).Nonempty from ⟨0,le_rfl,by linarith⟩) fc.norm.continuousOn
  exact physical_late_fdd ap M P large L w left right ab F fc ‖F x‖ (norm_nonneg _)
    (fun z hz=>maximal hz) _ (loadGram_psd ap ab F fc) (loadGram_quadratic ap ab F fc)

#print axioms exact_late_joint_limit
end KiwiLean.R007.BlockFourier.MacroBridge
