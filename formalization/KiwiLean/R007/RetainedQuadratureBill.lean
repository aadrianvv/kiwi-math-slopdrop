import KiwiLean.R007.PhysicalPacketLocalLaw
import KiwiLean.R007.ExactPhysicalReadout
/-! Genuine physical quadrature after survival, on every cell of a packet,
for every integer threshold simultaneously.  The price is proportional to
the actual rare Gaussian survival, not merely an unconditioned Lp error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem raw_nonnegative_tail {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsFiniteMeasure P]
    (F:Ω→ℝ)(f0:∀x,0≤F x){p:ℕ}(fi:Integrable (fun z=>(F z)^p) P){K:ℝ}
    (bound:(∫x,(F x)^p ∂P)≤K){y:ℝ}(yp:0<y):
    P.real {z|y≤F z}≤K/y^p:=by
  let G:={z:Ω|y^p≤(F z)^p}
  have M:=mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun z=>F z^p)
    (ae_of_all _ (fun z=>pow_nonneg (f0 z) p)) fi (y^p)
  apply (measureReal_mono (s₂:=G) (fun z h=>pow_le_pow_left₀ yp.le h p) (measure_ne_top P G)).trans
  apply (le_div_iff₀ (pow_pos yp _)).mpr
  rw [mul_comm];exact M.trans bound

theorem retained_quadrature_packet {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ){L n:ℕ}(lp:0<L)(_np:0<n)(_nl:n≤L)
    (_T₁:1≤T)(_finish:Real.log ((L:ℝ)+n)≤T)(_times:∀i,t i∈Icc 0 T)(_levels:∀i,0≤k i),
    let A:={z|∀i,J (physicalLoad T (t i)) z≤k i}
    let B:=fun z=>(2*(L:ℝ))*∑i:Fin n,|J (quLoad (L+i.val) (by omega)) z|
    (∀ᵐz ∂P.restrict A,∀d:ℕ,abs (∑i:Fin n,
        (min 1 ((d:ℝ)/(L+i.val:ℕ))*J (unitCellLoad (L+i.val)) z-
            J (trueCappedCell d (L+i.val) (by omega)) z))≤min 1 ((d:ℝ)/L)*B z) ∧
    ∀(p:ℕ){y:ℝ},0<y→(P.restrict A).real {z|y≤B z}≤
                   P.real A*C*Real.sqrt (2^p*normalMoment p/y^p):=by
  obtain ⟨C,c0,S⟩:=physical_local_mark_price law
  refine ⟨C,c0,?_⟩
  intro ι _ T t k L n lp np nl T₁ fin times levels A B
  obtain ⟨_,bound,mom⟩:=quad_envelope L n lp np nl J law
  constructor
  · apply ae_restrict_of_ae
    apply ae_all_iff.mpr;intro d
    have H:=ae_all_iff.mpr (fun i:Fin n=>actual_cell_readout J d (L+i.val) (by omega))
    filter_upwards [H] with z h
    convert bound z d using 2
    exact sum_congr rfl fun i _=>h i
  intro p y yp
  let u:=fun i:Fin n=>quadratureTail (L+i.val)
  let mu:=fun i:Fin n=>quadrature_meas (L+i.val)
  let hu:=fun i:Fin n=>quad_cell_mem (show 0<L+i.val by omega)
  have sup(i:Fin n)(x:ℝ)(out:x∉Ioc (L:ℝ) ((L:ℝ)+n)):u i x=0:=by
    unfold u quadratureTail
    apply indicator_of_notMem
    intro cell;apply out
    have a:=cell.1;have b:=cell.2;change ((L+i.val:ℕ):ℝ)<x at a
    change x≤((L+i.val:ℕ):ℝ)+1 at b
    have I:((i.val:ℝ)+1)≤n:=by exact_mod_cast i.isLt
    push_cast at a b
    exact ⟨by linarith only [a,Nat.cast_nonneg (α:=ℝ) i.val],by linarith only [b,I]⟩
  let f:=fun x:Fin n→ℝ=>(2*(L:ℝ))*∑i:Fin n,|x i|
  have mf:Measurable f:=measurable_const.mul (Finset.measurable_fun_sum _ (fun i _=>by
    simpa only [Real.norm_eq_abs] using (measurable_pi_apply (X:=fun _:Fin n=>ℝ) i).norm))
  have M:=S t k lp nl T₁ fin times levels u mu hu sup {x|y≤f x} (measurableSet_le measurable_const mf)
  change (P.restrict A).real {z|y≤B z} ≤ P.real A*C*Real.sqrt (P.real {z|y≤B z}) at M
  refine M.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (mul_nonneg measureReal_nonneg c0))
  exact raw_nonnegative_tail P B (fun z=>by dsimp only [B];positivity) (mom p).1 (mom p).2 yp
#print axioms retained_quadrature_packet
end KiwiLean.R007.Gaussian
