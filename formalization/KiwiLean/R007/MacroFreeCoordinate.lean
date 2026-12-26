import KiwiLean.R007.MacroCompactMinimum
import KiwiLean.P4a.IsonormalLaw
/-! Remove the independent-final-coordinate assumption in the compact
minimum argument. The free scalar is projected from the *same*
isonormal family; exact area charges and arbitrary measurable
functionals of the orthogonal data remain in its partner coordinate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Macro
open Set ProbabilityTheory MeasureTheory Filter KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω E I C:Type} [MeasurableSpace Ω] {P:Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J:E →ₗᵢ[ℝ] Lp ℝ 2 P}

def coefficient (v u:E):ℝ:=⟪v,u⟫/‖u‖^2
def residual (v u:E):E:=v-(coefficient v u)•u

theorem residual_orthogonal {u:E} (hu:u≠0) (v:E):⟪residual v u,u⟫=0 := by
  simp only [residual,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    coefficient,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)),sub_self]

def observation (f:I→E) (charge:C→E) (u:E):I⊕C→E:=Sum.elim (fun i=>residual (f i) u) charge
def observed (J:E →ₗᵢ[ℝ] Lp ℝ 2 P) (f:I→E) (charge:C→E) (u:E) (ω:Ω):I⊕C→ℝ:=
  fun j=>J (observation f charge u j) ω
theorem observed_measurable (J:E →ₗᵢ[ℝ] Lp ℝ 2 P) (f:I→E) (g:C→E) (u:E):Measurable (observed J f g u):=
  Measurable.of_eval (fun _=>eval_meas J _)

theorem free_coordinate
    (law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P) (f:I→E) (g:C→E)
    (u:E) (hu:u≠0) (hg:∀j,⟪g j,u⟫=0):
    IndepFun (observed J f g u) ⇑(J u) P := by
  have H:∀ j (t:Unit),⟪observation f g u j,u⟫=0:=by
    rintro (i|c) _;exact residual_orthogonal hu _;exact hg c
  exact (eval_indep law (observation f g u) (fun _:Unit=>u) H).comp measurable_id (measurable_pi_apply ())

theorem shared_coordinate [Countable I] (f:I→E) (g:C→E) (u:E):
    ∀ᵐ ω ∂P,∀i,J (f i) ω = observed J f g u ω (Sum.inl i)+J u ω*coefficient (f i) u := by
  apply ae_all_iff.mpr
  intro i
  let c:=coefficient (f i) u
  change ∀ᵐ ω ∂P,J (f i) ω = J (f i-c•u) ω+J u ω*c
  rw [map_sub,map_smul]
  filter_upwards [Lp.coeFn_sub (J (f i)) (c•J u),Lp.coeFn_smul c (J u)] with ω h₁ h₂
  rw [h₁]
  change _=J (f i) ω-(c•J u) ω+J u ω*c
  rw [h₂]
  change _=J (f i) ω-c*(J u ω)+J u ω*c
  ring

/-- Atomlessness on the *actual* Gaussian probability space, even with
an arbitrary extra measurable drift supplied by the residual and the
area charges. Indexed by a countable dense set of compact times,
whose infimum equals the continuous compact minimum. -/
theorem actual_minimum_no_atom [Countable I] [Nonempty I]
    (law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P) (f:I→E) (g:C→E)
    (u:E) (hu:u≠0) (hg:∀j,⟪g j,u⟫=0)
    (drift:(I⊕C→ℝ)→I→ℝ) (κ:ℝ) (hk:0<κ) (hs:∀i,κ≤coefficient (f i) u)
    (bd:∀ᵐ z ∂P.map (observed J f g u),∀s:ℝ,
      BddBelow (range fun i=>z (Sum.inl i)+drift z i+s*coefficient (f i) u))
    (meas:Measurable (fun z:(I⊕C→ℝ)×ℝ=>output
      (fun z i=>z (Sum.inl i)+drift z i) (fun i=>coefficient (f i) u) z.1 z.2))
    (level:ℝ):
    P {ω|(⨅i,J (f i) ω+drift (observed J f g u ω) i)=level}=0 := by
  let : IsProbabilityMeasure P:=(law u).isProbabilityMeasure
  let B:=fun (z:I⊕C→ℝ) (i:I)=>z (Sum.inl i)+drift z i
  let s:=fun i=>coefficient (f i) u
  let A:Set ((I⊕C→ℝ)×ℝ):={z|output B s z.1 z.2=level}
  have mA:MeasurableSet A:=meas (measurableSet_singleton level)
  have mX:=observed_measurable J f g u
  have mY:=eval_meas J u
  have v:‖u‖₊^2≠0:=pow_ne_zero _ (nnnorm_ne_zero_iff.mpr hu)
  let : NullSingletonClass (gaussianReal 0 (‖u‖₊^2)):=nullSingletonClass_gaussianReal v
  have N:((P.map (observed J f g u)).prod (gaussianReal 0 (‖u‖₊^2))) A=0:=by
    apply Measure.measure_prod_null_of_ae_null mA
    filter_upwards [bd] with z h
    exact Set.Subsingleton.measure_zero
      (fun x hx y hy => (strict_minimum B s hk hs z h).injective
        ((show output B s z x=level from hx).trans (show output B s z y=level from hy).symm)) _
  have P₀:P ((fun ω=>(observed J f g u ω,J u ω)) ⁻¹' A)=0:=by
    rw [←Measure.map_apply (mX.prodMk mY) mA,(free_coordinate law f g u hu hg).map_prod_eq_prod_map_map
      mX.aemeasurable mY.aemeasurable,(law u).map_eq]
    exact N
  refine (measure_congr ?_).trans P₀
  filter_upwards [shared_coordinate (J:=J) f g u] with ω eq
  have K:(⨅i,J (f i) ω+drift (observed J f g u ω) i)=output B s (observed J f g u ω) (J u ω):=by
    apply congrArg sInf
    apply congrArg range
    funext i
    rw [eq i]
    dsimp [B,s]
    ring
  change ((⨅i,J (f i) ω+drift (observed J f g u ω) i)=level) = (output B s (observed J f g u ω) (J u ω)=level)
  rw [K]
#print axioms free_coordinate
#print axioms actual_minimum_no_atom
end KiwiLean.R007.Macro

