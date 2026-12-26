import KiwiLean.R007.PositivePacketLogGram
import KiwiLean.R007.PhysicalCellWhiteLaw
import KiwiLean.R007.LogCell
/-! Identical *joint* readout of physical cells and every monitoring time.
This is the interface needed to transfer a quadrature bound involving the
actual cell marks AND the same continuum persistence numerator. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal RealInnerProductSpace

def positiveStencil (T:ℝ):ℕ⊕ℝ→ℝ→ℝ:=
  Sum.elim (fun i=>(physicalCell i).indicator (fun _=>1)) (physicalFun T)
theorem stencil_meas (T:ℝ)(j:ℕ⊕ℝ):Measurable (positiveStencil T j):=by
  cases j with
  | inl i=>exact measurable_const.indicator measurableSet_Ioc
  | inr t=>exact (by unfold physicalWeight;fun_prop : Measurable (physicalWeight t)).indicator measurableSet_Ioc

theorem stencil_mem (T:ℝ)(j:ℕ⊕ℝ):MemLp (positiveStencil T j) 2 volume:=by
  cases j with
  | inl i=>
    apply memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _ (.inr ?_)
    rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top
  | inr t=>exact physical_mem T t

theorem positive_stencil_zero (T:ℝ)(j:ℕ⊕ℝ){x:ℝ}(ox:x∉Ioi 0): positiveStencil T j x=0:=by
  have xx:x≤0:=not_lt.mp ox
  cases j with
  | inl i=>
    change (physicalCell i).indicator (fun _:ℝ=>(1:ℝ)) x = 0
    exact indicator_of_notMem (fun (hx:x∈physicalCell i)=>xx.not_gt (lt_of_le_of_lt (Nat.cast_nonneg i) hx.1)) (fun _:ℝ=>(1:ℝ))
  | inr t=>
    change (Ioc 1 (exp T)).indicator (physicalWeight t) x = 0
    exact indicator_of_notMem (fun (hx:x∈Ioc 1 (exp T))=>xx.not_gt (lt_trans zero_lt_one hx.1)) (physicalWeight t)

theorem positive_stencil_identifies (T:ℝ)(j:ℕ⊕ℝ):
    (stencil_mem T j).toLp _=Sum.elim unitCellLoad (physicalLoad T) j ∧
    (positive_pull_mem (stencil_meas T j) (stencil_mem T j)).toLp _=
      Sum.elim logCell (interior T) j:=by
  cases j with
  | inl i=>
    refine ⟨rfl,?_⟩
    apply Lp.ext
    filter_upwards [(positive_pull_mem (stencil_meas T (.inl i)) (stencil_mem T (.inl i))).coeFn_toLp,logCell_ae i] with s h k
    change _ = logCell i s
    rw [h,k]
    by_cases E:exp s∈Ioc (i:ℝ) ((i:ℝ)+1) <;> simp [logPull,positiveStencil,physicalCell,cellFun,E]
  | inr t=>
    refine ⟨rfl,?_⟩
    apply Lp.ext
    filter_upwards [(positive_pull_mem (stencil_meas T (.inr t)) (stencil_mem T (.inr t))).coeFn_toLp,
      localLoad_ae (Ioc 0 T) measurableSet_Ioc t] with s h k
    change _ = localLoad (Ioc 0 T) measurableSet_Ioc t s
    rw [h,k]
    have I:exp s∈Ioc 1 (exp T) ↔ s∈Ioc 0 T:=by simp [Set.mem_Ioc,Real.one_lt_exp_iff]
    by_cases E:s∈Ioc 0 T
    · change exp (s/2)*((Ioc 1 (exp T)).indicator (physicalWeight t)) (exp s)=_
      rw [indicator_of_mem (I.2 E),indicator_of_mem E];exact pull_physicalWeight t
    · change exp (s/2)*((Ioc 1 (exp T)).indicator (physicalWeight t)) (exp s)=_
      rw [indicator_of_notMem (mt I.1 E),indicator_of_notMem E,mul_zero]

theorem physical_log_joint_cells_and_survival {Ω Ω':Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P:Measure Ω}{Q:Measure Ω'}{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}{I:Driving→ₗᵢ[ℝ]Lp ℝ 2 Q}
    (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (ilaw:∀ u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q)(T:ℝ):
    IdentDistrib (fun w j=>J (Sum.elim unitCellLoad (physicalLoad T) j) w)
      (fun z j=>I (Sum.elim logCell (interior T) j) z) P Q:=by
  have H:=positive_packet_log_law law ilaw (positiveStencil T) (stencil_meas T) (stencil_mem T)
    (fun j _=>positive_stencil_zero T j)
  simpa only [(positive_stencil_identifies T _).1,(positive_stencil_identifies T _).2] using H
#print axioms physical_log_joint_cells_and_survival
end KiwiLean.R007.Gaussian
