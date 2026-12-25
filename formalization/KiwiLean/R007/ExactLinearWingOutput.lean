import KiwiLean.R007.ExactFourWingRegression
import Mathlib.Topology.ContinuousMap.Algebra
/-! Linearity of the actual four noise loads and the fixed two-area
regression, including arbitrary finite collections of simultaneous
physical test functions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal RealInnerProductSpace
variable {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]

def coeffMap (u:E):E→ₗ[ℝ]ℝ where
  toFun x:=Macro.coefficient x u
  map_add' x y:=by simp [Macro.coefficient,inner_add_left,add_div]
  map_smul' c x:=by simp [Macro.coefficient,real_inner_smul_left];ring

def resMap (u:E):E→ₗ[ℝ]E:=LinearMap.id-(coeffMap u).smulRight u
def pinnedMap (g:Bool→E):E→ₗ[ℝ]E:=(resMap (g true)).comp (resMap (g false))
def pinValue (g:Bool→E)(t:Bool→ℝ):E→ₗ[ℝ]ℝ:=(t false) • coeffMap (g false)+(t true) • coeffMap (g true)
theorem pinnedMap_apply (g:Bool→E)(x:E):pinnedMap g x=removeCharges g x:=rfl
theorem pinValue_apply (g:Bool→E)(t:Bool→ℝ)(x:E):pinValue g t x=pinShift g t x:=by
  change t false*Macro.coefficient x (g false)+t true*Macro.coefficient x (g true)=_
  unfold pinShift;ring

def wingCM {a b:ℝ}(p:0<a)(h:a≤b):C(ℝ,ℝ)→ₗ[ℝ]Wing a b where
  toFun f:=wing p h f f.continuous
  map_add' f g:=by
    unfold wing
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr;apply ae_of_all;intro y
    change (f y+g y)*_=f y*_+g y*_
    exact add_mul _ _ _
  map_smul' r f:=by
    unfold wing
    rw [←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr;apply ae_of_all;intro y
    change (r*f y)*_=r*(f y*_)
    exact mul_assoc _ _ _

def fourInsertion {V:Type*}[AddCommGroup V][Module ℝ V](s:Bool):(V×V)→ₗ[ℝ](Fin 4→V) where
  toFun x:=if s then ![0,x.1,0,x.2] else ![x.1,0,x.2,0]
  map_add' x y:=by
    cases s <;> funext i <;> fin_cases i <;> simp
  map_smul' c x:=by
    cases s <;> funext i <;> fin_cases i <;> simp

def shapeLinear {a b:ℝ}(s:Bool):(Wing a b×Wing a b)→ₗ[ℝ]FourWing a b where
  toFun z:=pairLoad s z.1 z.2
  map_add' v w:=by
    cases s
    · exact congrArg (WithLp.toLp 2) ((fourInsertion false).map_add v w)
    · exact congrArg (WithLp.toLp 2) ((fourInsertion true).map_add v w)
  map_smul' c v:=by
    cases s
    · exact congrArg (WithLp.toLp 2) ((fourInsertion false).map_smul c v)
    · exact congrArg (WithLp.toLp 2) ((fourInsertion true).map_smul c v)

def asWingLoads {a b:ℝ}(p:0<a)(h:a≤b)(s:Bool): (C(ℝ,ℝ)×C(ℝ,ℝ))→ₗ[ℝ]FourWing a b:=
   (shapeLinear s).comp ((wingCM p h).prodMap (wingCM p h))

theorem weighted_evaluation {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}(J:E→ₗᵢ[ℝ]Lp ℝ 2 P)
    {i:Type}[Fintype i](x:i→E)(w:i→ℝ):
    (fun z=>J (∑j,w j • x j) z)=ᵐ[P](fun z=>∑j,w j*J (x j) z):=by
  rw [map_sum];simp_rw[map_smul]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have eq:∀ᵐ z ∂P,∀j,(w j • J (x j)) z=w j*J (x j) z:=ae_all_iff.mpr (fun j=>Lp.coeFn_smul ..)
  filter_upwards [eq] with z h
  exact sum_congr rfl fun j _=>h j

#print axioms asWingLoads
#print axioms weighted_evaluation
end KiwiLean.R007.BlockFourier.MacroBridge
