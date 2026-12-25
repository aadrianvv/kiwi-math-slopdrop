import KiwiLean.R007.ExactMacroLoadGram
import KiwiLean.R007.MacroFreeCoordinate
import Mathlib.MeasureTheory.Function.L2Space
/-! An actual Hilbert realization of the late-wing Gaussian covariance.
The same four physical noises supply both area pins and both families of
cut inequalities.  In wing order (row λ,row γ,column λ,column γ), the
direction (+1,0,-1,0) preserves both pins. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped Topology RealInnerProductSpace Interval

abbrev Wing (a b:ℝ):=Lp ℝ 2 (volume.restrict (Ioc a b))
abbrev FourWing (a b:ℝ):=PiLp 2 (fun _:Fin 4=>Wing a b)
def cellFunction (a:ℝ)(f:ℝ→ℝ)(y:ℝ):ℝ:=f y*sqrt (lowerClipDensity a y)

theorem wing_mem {a b:ℝ}(ap:0<a)(ab:a≤b)(f:ℝ→ℝ)(fc:Continuous f):
    MemLp (cellFunction a f) 2 (volume.restrict (Ioc a b)):=by
  have C:Continuous (cellFunction a f):=fc.mul (continuous_sqrt.comp (clip_density_continuous ap))
  obtain ⟨x,_,H⟩:=isCompact_Icc.exists_isMaxOn (show (Icc a b).Nonempty from ⟨a,le_rfl,ab⟩) C.norm.continuousOn
  apply MemLp.of_bound C.aestronglyMeasurable ‖cellFunction a f x‖
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with y hy
  exact H ⟨hy.1.le,hy.2⟩

def wing {a b:ℝ}(ap:0<a)(ab:a≤b)(f:ℝ→ℝ)(fc:Continuous f):Wing a b:=
  (wing_mem ap ab f fc).toLp _

theorem wing_inner {a b:ℝ}(ap:0<a)(ab:a≤b)(f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g):
    ⟪wing ap ab f fc,wing ap ab g gc⟫=(∫y in a..b,(f y*g y)*wingDensity y):=by
  rw [L2.inner_def,intervalIntegral.integral_of_le ab]
  apply integral_congr_ae
  filter_upwards [(wing_mem ap ab f fc).coeFn_toLp,(wing_mem ap ab g gc).coeFn_toLp,
    ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with y hf hg hy
  change (wing ap ab g gc y)*(wing ap ab f fc y)=(f y*g y)*wingDensity y
  change wing ap ab f fc y=cellFunction a f y at hf
  change wing ap ab g gc y=cellFunction a g y at hg
  rw [hf,hg];unfold cellFunction lowerClipDensity;rw [max_eq_right hy.1.le]
  have z:0≤wingDensity y:=by unfold wingDensity;positivity
  calc _=(f y*g y)*(sqrt (wingDensity y))^2:=by ring
       _=_:=by rw[sq_sqrt z]

def wingRow {a b:ℝ}(f:Wing a b):FourWing a b:=WithLp.toLp 2 ![f,-f,0,0]
def wingCol {a b:ℝ}(f:Wing a b):FourWing a b:=WithLp.toLp 2 ![0,0,-f,f]
def wingPin {a b:ℝ}(f:Wing a b)(γ:Bool):FourWing a b:=
  if γ then WithLp.toLp 2 ![0,f,0,f] else WithLp.toLp 2 ![f,0,f,0]
def freeWing {a b:ℝ}(f:Wing a b):FourWing a b:=WithLp.toLp 2 ![f,0,-f,0]

theorem four_geometry {a b:ℝ}(f g:Wing a b):
    ⟪wingRow f,freeWing g⟫=⟪f,g⟫ ∧ ⟪wingCol f,freeWing g⟫=⟪f,g⟫ ∧
    (∀γ,⟪wingPin f γ,freeWing g⟫=0) ∧ ‖freeWing g‖^2=2*⟪g,g⟫:=by
  refine ⟨?_,?_,?_,?_⟩
  · rw[PiLp.inner_apply];simp [wingRow,freeWing,Fin.sum_univ_succ]
  · rw[PiLp.inner_apply];simp [wingCol,freeWing,Fin.sum_univ_succ]
  · intro γ;cases γ <;> rw[PiLp.inner_apply] <;> simp [wingPin,freeWing,Fin.sum_univ_succ]
  · rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
    simp [freeWing,Fin.sum_univ_succ,two_mul]

/-- Difference-channel response to the actual white-noise coordinate.
Both charges are exactly unchanged, and the bound is independent of
the number or positions of all tests in the bounded interval. -/
theorem late_uniform_direction {a b:ℝ}(ap:0<a)(ab:a<b):
    let q:=wing ap ab.le (fun _=>1) continuous_const
    let s:=freeWing q
    s≠0 ∧ (∀p,⟪wingPin (wing ap ab.le id continuous_id) p,s⟫=0) ∧
    ∀(f:ℝ→ℝ)(fc:Continuous f)(α:ℝ), (∀y∈Icc a b,α≤f y) →
       α/2≤Macro.coefficient (wingRow (wing ap ab.le f fc)) s ∧
       α/2≤Macro.coefficient (wingCol (wing ap ab.le f fc)) s:=by
  intro q s
  have C:ContinuousOn wingDensity (Icc a b):=by
    apply (clip_density_continuous ap).continuousOn.congr
    intro x hx;unfold lowerClipDensity;rw[max_eq_right hx.1]
  have I:=C.intervalIntegrable_of_Icc (μ:=volume) ab.le
  let V:=∫y in a..b,wingDensity y
  have vp:0<V:=intervalIntegral.intervalIntegral_pos_of_pos_on I (fun y hy=>by
    have H:=ap.trans hy.1;unfold wingDensity
    exact div_pos (exp_pos _) (sq_pos_of_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr H))))) ab
  have pp: ⟪q,q⟫=V:=by rw[wing_inner ap ab.le];simp[V]
  have S:‖s‖^2=2*V:=(four_geometry q q).2.2.2.trans (by rw[pp])
  have nz:s≠0:=by intro hz;rw[hz,norm_zero,zero_pow (by decide:2≠0)] at S;linarith
  refine ⟨nz,(four_geometry _ q).2.2.1,?_⟩
  intro f fc α low
  let t:=wing ap ab.le f fc
  have N:α*V≤⟪t,q⟫:=by
    rw [wing_inner ap ab.le]
    simp only [mul_one]
    rw [show α*V=∫y in a..b,α*wingDensity y by dsimp[V];rw[intervalIntegral.integral_const_mul] ]
    apply intervalIntegral.integral_mono_on ab.le (I.const_mul α) ((fc.continuousOn.mul C).intervalIntegrable_of_Icc ab.le)
    intro x hx
    apply mul_le_mul_of_nonneg_right (low x hx);unfold wingDensity;positivity
  change α/2≤⟪wingRow t,freeWing q⟫/‖s‖^2 ∧ α/2≤⟪wingCol t,freeWing q⟫/‖s‖^2
  rw [S,(four_geometry t q).1,(four_geometry t q).2.1,and_self]
  apply (le_div_iff₀ (mul_pos (by norm_num) vp)).mpr
  linarith

#print axioms late_uniform_direction
end KiwiLean.R007.BlockFourier.MacroBridge
