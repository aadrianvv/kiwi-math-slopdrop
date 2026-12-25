import KiwiLean.R007.RetainedThermalCurve
import KiwiLean.R007.GenericCurveBudget
/-! Relative all-integer amplitude correction for both channels of a
rotated physical sampler. Uses the actual wall price and joint original
cell law, not a surrogate marginal normal after conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockFourier KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem retained_arbitrary_packet {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{L n:ℕ}(_lp:0<L)(_nl:n≤L)(p:ℕ)(η:ℕ→ℝ){ε:ℝ}(_ep:0≤ε)(_D:∀i∈range n,abs (η i)≤ε),
    let x:=fun (w:Ω)(i:Fin n)=>J (unitCellLoad (L+i.val)) w
    ∃E:(Fin n→ℝ)→ℝ, Measurable E ∧
      (∀w,0≤E (x w)) ∧
      (∀w d,abs (thresholdCurve L η (x w) d)≤min 1 ((d:ℝ)/L)*E (x w)) ∧
      ∀{ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ)(_T₁:1≤T)(_finish:Real.log ((L:ℝ)+n)≤T)
           (_times:∀i,t i∈Icc 0 T)(_levels:∀i,0≤k i),
      let A:={z|∀i,J (physicalLoad T (t i)) z≤k i}
      ∀{y:ℝ},0<y→(P.restrict A).real {w|y≤E (x w)}≤P.real A*C*
        Real.sqrt ((2:ℝ)^p*(1+2^p)*((ε*Real.sqrt (n:ℝ))^p*KiwiLean.R007.BlockFourier.normalMoment p)/y^p):=by
  obtain ⟨C,c0,S⟩:=physical_local_mark_price law
  refine ⟨C,c0,?_⟩
  intro L n lp nl p η ε ep D x
  obtain ⟨E,em,e0,all,integr,lim⟩:=all_discrepancy_curve L n p lp nl η ep D
  refine ⟨E,em,fun w=>e0 (x w),fun w=>all (x w),?_⟩
  intro ι _ T t k T₁ fin times levels A y yp
  let u:=fun i:Fin n=>(physicalCell (L+i.val)).indicator (fun _:ℝ=>(1:ℝ))
  have mu(i:Fin n):Measurable (u i):=measurable_const.indicator measurableSet_Ioc
  have hu(i:Fin n):MemLp (u i) 2 volume:=stencil_mem 0 (.inl (L+i.val))
  have uu(i:Fin n):(hu i).toLp (u i)=unitCellLoad (L+i.val):=rfl
  have sup(i:Fin n)(v:ℝ)(out:v∉Ioc (L:ℝ) ((L:ℝ)+n)):u i v=0:=by
    unfold u;apply indicator_of_notMem
    intro cell;apply out
    have a:=cell.1;have b:=cell.2;change ((L+i.val:ℕ):ℝ)<v at a
    change v≤((L+i.val:ℕ):ℝ)+1 at b
    have I:((i.val:ℝ)+1)≤n:=by exact_mod_cast i.isLt
    push_cast at a b
    exact ⟨by linarith only [a,Nat.cast_nonneg (α:=ℝ) i.val],by linarith only [b,I]⟩
  have Q:=S t k lp nl T₁ fin times levels u mu hu sup {z|y≤E z} (measurableSet_le measurable_const em)
  simp only [uu] at Q
  apply Q.trans;apply mul_le_mul_of_nonneg_left _ (mul_nonneg measureReal_nonneg c0);apply Real.sqrt_le_sqrt
  have V:=unit_physical_cells J law L n
  have mset:MeasurableSet {z|y≤E z}:=measurableSet_le measurable_const em
  have Ebase:= V.measure_preimage mset.nullMeasurableSet
  change P {w|y≤E (x w)} = _ at Ebase
  change (P {w|y≤E (x w)}).toReal ≤ _
  rw [Ebase]
  exact raw_nonnegative_tail _ E e0 integr lim yp

#print axioms retained_arbitrary_packet
end KiwiLean.R007.Gaussian
