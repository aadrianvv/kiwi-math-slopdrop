import KiwiLean.R007.ExactMacroReserveCurvature
import KiwiLean.R007.PhysicalVarianceRiemann
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
/-! Genuine L²([l,u],dx) reserve with zero response to both exterior
monitors, and a strictly positive linear response to the physical
Boltzmann area charge. No inverse Gram matrix or guessed test vector. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroReserve
open Set Filter MeasureTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Topology

abbrev Cell (l u:ℝ):=Lp ℝ 2 (volume.restrict (Ioo l u))
def oneLoad (l u:ℝ):Cell l u:=(memLp_const (μ:=volume.restrict (Ioo l u)) (p:=2) (1:ℝ)).toLp _
theorem inverseMem (l u:ℝ)(lp:0<l):MemLp (fun x:ℝ=>1/x) 2 (volume.restrict (Ioo l u)):=by
  refine MemLp.of_bound (by fun_prop) (1/l) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo l u) measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs,abs_of_pos (div_pos zero_lt_one (lp.trans hx.1))]
  exact one_div_le_one_div_of_le lp hx.1.le
def inverseLoad (l u:ℝ)(lp:0<l):Cell l u:=(inverseMem l u lp).toLp _

theorem physical_mem (l u:ℝ)(lp:0<l):MemLp cellSD 2 (volume.restrict (Ioo l u)):=by
  refine MemLp.of_bound (by unfold cellSD;fun_prop) 1 ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo l u) measurableSet_Ioo] with x hx
  have P:=lp.trans hx.1
  rw [Real.norm_eq_abs,abs_of_pos (cell_sd_positive P),physical_sinh_formula P]
  simpa only [continuumSD,ite_true] using
    (continuum_sd_anti (show (0:ℝ)∈Ici 0 by simp) (show x∈Ici 0 from P.le) P.le)
def areaLoad (l u:ℝ)(lp:0<l):Cell l u:=(physical_mem l u lp).toLp _
def exportSpan (l u:ℝ)(lp:0<l):Submodule ℝ (Cell l u):=Submodule.span ℝ {oneLoad l u,inverseLoad l u lp}

theorem area_outside {l u:ℝ}(lp:0<l)(lu:l<u):
    areaLoad l u lp∉exportSpan l u lp:=by
  intro h
  obtain ⟨A,B,e⟩:=Submodule.mem_span_pair.mp h
  apply volatility_distinct_ae lp lu A B
  have one:⇑(oneLoad l u)=ᵐ[volume.restrict (Ioo l u)] fun _=>1:=
    (memLp_const (μ:=volume.restrict (Ioo l u)) (p:=2) (1:ℝ)).coeFn_toLp
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo l u) measurableSet_Ioo,one,
    (inverseMem l u lp).coeFn_toLp,(physical_mem l u lp).coeFn_toLp,
    Lp.coeFn_smul A (oneLoad l u),Lp.coeFn_smul B (inverseLoad l u lp),
    Lp.coeFn_add (A • oneLoad l u) (B • inverseLoad l u lp)] with x hx h1 hi hs hA hB hsum
  change inverseLoad l u lp x = _ at hi
  change areaLoad l u lp x = _ at hs
  have E:=congrArg (fun w:Cell l u=>w x) e
  change (A • oneLoad l u+B • inverseLoad l u lp) x=areaLoad l u lp x at E
  rw [hsum] at E
  change (A • oneLoad l u) x+(B • inverseLoad l u lp) x=_ at E
  rw [hA,hB] at E
  change A*(oneLoad l u x)+B*(inverseLoad l u lp x)=areaLoad l u lp x at E
  rw [h1,hi,hs,physical_sinh_formula (lp.trans hx.1)] at E
  change thermalSD x=A+B/x
  unfold thermalSD continuumSD at *
  rw [ite_eq_right (lp.trans hx.1).ne'] at E
  convert E.symm using 1 <;> ring

/-- The area's component invisible to both exterior readouts exists
and contributes exactly its squared norm to the area readout. -/
theorem positive_reserve {l u:ℝ}(lp:0<l)(lu:l<u):
    ∃h:Cell l u, 0<‖h‖ ∧
      ⟪oneLoad l u,h⟫=0 ∧ ⟪inverseLoad l u lp,h⟫=0 ∧
      ⟪areaLoad l u lp,h⟫=‖h‖^2:=by
  let K:=exportSpan l u lp
  have : FiniteDimensional ℝ K:=FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton _).insert _)
  obtain ⟨v,hv,h,hh,eq⟩:=K.exists_add_mem_mem_orthogonal (areaLoad l u lp)
  have hn:h≠0:=by
    intro z;rw [z,add_zero] at eq
    exact area_outside lp lu (eq ▸ hv)
  have h1:oneLoad l u∈K:=Submodule.subset_span (by simp)
  have h2:inverseLoad l u lp∈K:=Submodule.subset_span (by simp)
  refine ⟨h,norm_pos_iff.mpr hn,K.inner_right_of_mem_orthogonal h1 hh,
    K.inner_right_of_mem_orthogonal h2 hh,?_⟩
  rw [eq,inner_add_left,K.inner_right_of_mem_orthogonal hv hh,zero_add,real_inner_self_eq_norm_sq]

#print axioms positive_reserve
end KiwiLean.R007.BlockFourier.MacroReserve

