import KiwiLean.R404.Dec24ShapePairShortRadius
import KiwiLean.R404.Dec24ShapeShrinkingEnergy
import KiwiLean.R404.Dec24ShapeEnergyInversion
import KiwiLean.R404.Dec24ShapeFisherMarkedEnvelope
import KiwiLean.R404.Dec24UniformDyadicFisher
import KiwiLean.R404.Dec24ShapeDyadicFisherRadius
/-! A vanishing-near-diagonal two-mark read has a negligible exact
single-volume terminal atom. This uses zeroth (not derivative) Fourier
inversion with the *small true* L² energy, uniformly in n. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ShapeMicroscopic
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology
open RectangleCrossing

def pairLift (h:(ShapeXY×ShapeXY)→ᵇℝ):(Fin 2→ShapeXY)→ᵇℝ :=
  h.compContinuous ⟨fun y=>(y 0,y 1),(continuous_apply 0).prodMk (continuous_apply 1)⟩

theorem boxWeight_pairLift (h:(ShapeXY×ShapeXY)→ᵇℝ) (R:ℝ):
    boxWeight (pairLift h) R=shapePairWeight h R:=by
  funext x
  simp only [boxWeight,shapePairWeight,areaPoint_eq_scaled_coordinates]
  rfl

theorem pair_terminal_vanish {lam K A:ℝ} (P:NearCriticalSpatialPath lam)
    (sides:∀s:ℕ,0<s→CrosscutTwoSides s) (fisher:UniformOrdinaryFisher P.p) (A0:0≤A)
    (arm:∀ᶠ R:ℝ in atTop,∀L:ℕ,0<L→(L:ℝ)≤euclideanCutoffBoxScale K*R/2→
      (siteLaw (P.p R)).real {ω|(L:ℝ≥0∞)≤clusterRadius ω}≤A*(L:ℝ)^(-armExponent))
    (h:ℕ→(ShapeXY×ShapeXY)→ᵇℝ) (unit:∀j z,0≤h j z ∧ h j z≤1)
    (off:∀ᵐ y:Fin 2→ShapeXY ∂volume,Tendsto (fun j=>h j (y 0,y 1)) atTop (𝓝 0))
    (supp:∀j R,0<R→∀x:Fin 2→Site,x∉shapeTupleBox 2 R (euclideanCutoffBoxScale K)→
      h j (RecordCross.areaPoint R (x 0),RecordCross.areaPoint R (x 1))=0)
    {η:ℝ}(ηp:0<η) :
    ∀ε>0,∀ᶠ j:ℕ in atTop,∀ᶠ R:ℝ in atTop,∀s:ℕ,0<s→
      ((4*s:ℕ):ℝ)≤R→η*R≤2*((4*s:ℕ):ℝ)→∀n:ℕ,
      R^(armExponent+volumeExponent)*|shapePairTerminal (h j) (P.p R) R (4*s) n|≤ε:=by
  obtain ⟨t,K₁,k,sh,lo,a,b,c,ε,t20,k₁p,kp,shp,ep,lop,lo1,ap,bp,cp,hF⟩:=fisher
  obtain ⟨E,E0,γ,gp,env⟩:=exists_actual_terminal_marked_envelope 2 t20 k₁p kp shp ep lop lo1 ap bp cp simpleOuterFaceBoundary
  let d:=armExponent+volumeExponent
  have dp:0≤d:=by norm_num [d,armExponent,volumeExponent]
  let F:=fourierConstant volumeExponent γ 0
  have Fp:0<F:=fourierConstant_pos volumeExponent_pos gp _
  let C:=F*E*(2/η)^d
  have C0:0≤C:=mul_nonneg (mul_nonneg Fp.le E0) (Real.rpow_nonneg (by positivity) _)
  intro δ δp
  let ζ:=δ/(C+1)
  have cp1:0<C+1:=by linarith only [C0]
  have zp:0<ζ:=div_pos δp cp1
  have sm:C*ζ≤δ:=by
    change C*(δ/(C+1))≤δ
    rw [←mul_div_assoc];apply (div_le_iff₀ cp1).mpr;nlinarith only [δp]
  have energy:=shrinking_box_energy (by decide : 0<2) P.p A0 arm (fun j=>pairLift (h j))
    (fun j y=>unit j (y 0,y 1)) off (ζ^2) (sq_pos_of_pos zp)
  filter_upwards [energy] with j energyJ
  filter_upwards [energyJ,hF,eventually_gt_atTop (0:ℝ)] with R en allF Rp
  intro s sp sr cover n
  let r:=((4*s:ℕ):ℝ)
  let L:=shapeTupleBox 2 R (euclideanCutoffBoxScale K)
  let w:=shapePairWeight (h j) R
  let wc (x:Fin 2→Site):ℂ:=w x
  have rp:0<r:=by change (0:ℝ)<((4*s:ℕ):ℝ);exact_mod_cast (show 0<4*s by omega)
  obtain ⟨ε1,ε2,Fi⟩:=allF
  have en' := en r
  rw [boxWeight_pairLift] at en'
  have four:=marked_diff_from_terminal (P.p R) rp sr (sq_nonneg ζ) E0 gp L w en'
    (env sp (sides s sp) (P.p R) ε1 ε2 (Fi s sp sr) L wc) 0 n
  simp only [diff,Nat.cast_zero,add_zero,mul_one,Real.sqrt_sq zp.le] at four
  rw [shapePairTerminal_eq_poly (h j) _ Rp (supp j R Rp)]
  change R^d*|markedPolyAtom (P.p R) r L w n|≤δ
  apply (mul_le_mul_of_nonneg_left four (Real.rpow_nonneg Rp.le _)).trans
  change R^d*(F*(ζ*E)*r^(-d))≤δ
  calc
    _ = (F*(ζ*E))*(R^d*r^(-d)):=by ring
    _ ≤ (F*(ζ*E))*(2/η)^d:=mul_le_mul_of_nonneg_left (KiwiLean.R404.Shape.scaled_terminal_zero_power rp Rp ηp dp cover)
      (mul_nonneg Fp.le (mul_nonneg zp.le E0))
    _ = C*ζ:=by dsimp only [C];ring
    _ ≤ _:=sm

#print axioms pair_terminal_vanish
end KiwiLean.R404.Triangular.ShapeMicroscopic
end
