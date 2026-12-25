import KiwiLean.R033.ReflectedTailFloor
import KiwiLean.R033.PhysicalRightLaw
/-! Exact reflected tail cap on the original physical Brownian blocks
for the whole degree, not on independent copies after conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology
theorem physical_reflected_cap (F:FBM.{0} (1/2)):
    ∃D p:ℝ,0≤D ∧ 0<p ∧ ∀{Y:Type}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W](h:ℕ),2≤h→∀(e:ℕ→Y→F.Ω),iIndepFun e W→
    (∀j,MeasurePreserving (e j) W F.μ)→∀J:ℝ,2≤J/((h:ℝ)+2)→
    ∀{ι:Type}[Countable ι](v:ι→ℝ),(∀i,0≤v i)→
    let R:ℝ:=(h:ℝ)+2
    p≤W.real {z|∀i,smoothActualRead F h e (rightLoad true (v i) R J) z≤sqrt R*reflectedCoat D (v i)}:=by
  obtain ⟨D,p,d0,hp,U⟩:=unit_reflected_tail_floor F
  refine ⟨D,p,d0,hp,?_⟩
  intro Y my W wp h wh e ind law J j2 ι ci v vp
  let R:ℝ:=(h:ℝ)+2
  have r0:0<R:=by dsimp only [R];positivity
  have hp0:(0:ℝ)<h:=by exact_mod_cast (show 0<h by omega)
  have ab:2/R<1:=(div_lt_one r0).2 (by dsimp only [R];linarith only [hp0])
  have eq:=actual_right_law F W h e ind law J (fun i=>(true,v i)) (fun i=>reflectedCoat D (v i)) ab
  have U':p≤F.μ.real {z|∀i,unitRightRead F ab.le (J/R) (true,v i) z≤reflectedCoat D (v i)}:=
    (U (div_nonneg (by norm_num) r0.le) ab j2).trans (measureReal_mono (fun _ hz i=>hz _ (vp i)))
  apply (U'.trans_eq eq.symm).trans (measureReal_mono ?_ (measure_ne_top W _))
  intro z hz i
  have ai:(sqrt R)⁻¹*smoothActualRead F h e (rightLoad true (v i) R J) z≤reflectedCoat D (v i):=hz i
  have A:=mul_le_mul_of_nonneg_left ai (sqrt_nonneg R)
  simpa only [←mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr r0).ne',one_mul] using A

theorem reflected_small_relative {D w:ℝ}(d:0≤D)(w1:1≤w)(large:48*D≤w):
    sqrt (2*w)*reflectedCoat D w≤(sqrt w)⁻¹/2:=by
  have w0:0<w:=zero_lt_one.trans_le w1
  have s0:=sqrt_pos.mpr w0
  have eh:w^3/6≤exp w:=by convert (Real.pow_div_factorial_le_exp w w0.le 3) using 1; norm_num [Nat.factorial]
  have sw:sqrt (2:ℝ)≤2:=by nlinarith only [sq_sqrt (by norm_num:0≤(2:ℝ)),sqrt_nonneg 2]
  have target:2*sqrt 2*w*D*(1+w)≤exp w:=by
    apply le_trans _ eh
    have q:=mul_le_mul_of_nonneg_right sw (show 0≤2*w*D*(1+w) by positivity)
    have r:=mul_le_mul_of_nonneg_left (show 1+w≤2*w by linarith only [w1]) (show 0≤4*w*D by positivity)
    have s:=mul_le_mul_of_nonneg_right large (sq_nonneg w)
    nlinarith only [q,r,s]
  rw [sqrt_mul (by norm_num:0≤(2:ℝ)),reflectedCoat,exp_neg]
  field_simp [s0.ne',(exp_pos w).ne']
  rw [sq_sqrt w0.le]
  linarith only [target]

#print axioms physical_reflected_cap
#print axioms reflected_small_relative
end KiwiLean.R033
