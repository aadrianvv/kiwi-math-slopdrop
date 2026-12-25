import KiwiLean.R007.RetainedQuadratureBill
import KiwiLean.R007.FullTemperatureCurve
/-! Correct the actual variance-matched thermal white cells to unit white
increments at every threshold.  Relative price on the true physical wall,
with the crucial small factor L/M on an early packet. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockFourier KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem unit_physical_cells {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)(L n:ℕ):
    MeasurePreserving (fun w:Ω=>fun i:Fin n=>J (unitCellLoad (L+i.val)) w) P (normalCells (fun _=>1) n):=by
  let u:=fun i:Fin n=>unitCellLoad (L+i.val)
  have gram(i j:Fin n):⟪u i,u j⟫=(if i=j then (1:ℝ) else 0):=by
    simp only [u,unitCell_inner_eq,Nat.add_right_inj,Fin.val_inj]
  have I:iIndepFun (fun (i:Fin n) w=>J (u i) w) P:=
    (eval_gaussian law u).iIndepFun_of_covariance_eq_zero (fun i j ne=>by
       rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),eval_mean law,zero_mul,sub_zero]
       change (∫w,(J (u i) w)*(J (u j) w) ∂P)=0
       rw [eval_inner,gram,ite_eq_right ne])
  have laws(i:Fin n):HasLaw (fun w=>J (u i) w) (gaussianReal 0 1) P:=by
    have V:‖u i‖₊^2=1:=by
      apply NNReal.coe_injective
      change ‖u i‖^2=(1:ℝ)
      rw [←real_inner_self_eq_norm_sq,gram,ite_eq_left rfl]
    simpa only [V] using law (u i)
  exact (I.hasLaw_pi laws).measurePreserving (Measurable.of_eval (fun _=>eval_meas J _))

theorem retained_thermal_packet {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{L n:ℕ}(_lp:0<L)(_nl:n≤L){M:ℝ}(_mp:0<M)(_endcut:((L+n-1:ℕ):ℝ)≤M)(p:ℕ),
    let η:=fun i:ℕ=>cellSD (((L+i:ℕ):ℝ)/M)-1
    let x:=fun (w:Ω)(i:Fin n)=>J (unitCellLoad (L+i.val)) w
    ∃E:(Fin n→ℝ)→ℝ, Measurable E ∧
      (∀w,0≤E (x w)) ∧
      (∀w d,abs (thresholdCurve L η (x w) d)≤min 1 ((d:ℝ)/L)*E (x w)) ∧
      ∀{ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ)(_T₁:1≤T)(_finish:Real.log ((L:ℝ)+n)≤T)
           (_times:∀i,t i∈Icc 0 T)(_levels:∀i,0≤k i),
      let A:={z|∀i,J (physicalLoad T (t i)) z≤k i}
      ∀{y:ℝ},0<y→(P.restrict A).real {w|y≤E (x w)}≤P.real A*C*
        Real.sqrt ((2:ℝ)^p*(1+2^p)*((2*(L:ℝ)/M*Real.sqrt (n:ℝ))^p*KiwiLean.R007.BlockFourier.normalMoment p)/y^p):=by
  obtain ⟨C,c0,S⟩:=physical_local_mark_price law
  refine ⟨C,c0,?_⟩
  intro L n lp nl M mp endcut p η x
  obtain ⟨E,em,e0,all,integr,lim⟩:=all_temperature_curve L n p lp nl mp endcut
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
#print axioms retained_thermal_packet
end KiwiLean.R007.Gaussian
