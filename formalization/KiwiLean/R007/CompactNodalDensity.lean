import KiwiLean.R007.NodalWhiteLoad
import Mathlib.Analysis.SpecificLimits.Basic
/-! Genuine L² density of position readouts for every Lipschitz raw
load supported strictly inside a fixed cap. The mesh, stencil and
decoder may all be chosen before the horizon or survival event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Filter
open scoped ENNReal Topology

theorem compact_lipschitz_in_position_span {a b l r K M:ℝ} (al:a<l) (rb:r<b)
    (u:Driving) (f:ℝ→ℝ) (seen:⇑u=ᵐ[volume]f) (supp:∀x∉Icc l r,f x=0)
    (k0:0≤K) (lip:∀x y,|f x-f y|≤K*|x-y|) (bounded:∀x,|f x|≤M):
    u∈(Submodule.span ℝ (compactCells a b)).topologicalClosure:=by
  change u∈closure (Submodule.span ℝ (compactCells a b):Set Driving)
  apply Metric.mem_closure_iff.2;intro ε ep
  let V:=‖indicatorConstLp (μ:=volume) 2 (measurableSet_Icc (a:=a) (b:=b)) isCompact_Icc.measure_lt_top.ne (1:ℝ)‖
  let q:=fun n:ℕ=>1/((n:ℝ)+1)
  have qt:Tendsto q atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let err:=fun h:ℝ=>(K*h+(1-1/cosh (h/4))*M)*V
  have ec:ContinuousAt err 0:=by unfold err;fun_prop (disch:=exact (cosh_pos _).ne')
  have et:Tendsto (fun n=>err (q n)) atTop (𝓝 0):=by
    simpa only [err,zero_div,cosh_zero,div_one,sub_self,mul_zero,zero_mul,add_zero,Function.comp_def] using ec.tendsto.comp qt
  obtain ⟨n,ln,rn,en⟩:=((qt.eventually_lt_const (sub_pos.mpr al)).and
    ((qt.eventually_lt_const (sub_pos.mpr rb)).and (et.eventually_lt_const ep))).exists
  let h:=q n
  have hp:0<h:=by dsimp [h,q];positivity
  let s:Finset ℤ:=Finset.Icc ⌈l/h⌉ ⌊r/h⌋
  have nodes(j:ℤ):j∈s ↔ l≤(j:ℝ)*h ∧ (j:ℝ)*h≤r:=by
    simp only [s,Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hp,le_div_iff₀ hp]
  have no(j:ℤ)(hj:j∉s):f ((j:ℝ)*h)=0:=supp _ fun hmem=>hj ((nodes j).2 hmem)
  have mid(j:ℤ)(hj:j∈s):a≤(j:ℝ)*h-h ∧ (j:ℝ)*h+h≤b:=by
    obtain ⟨v,w⟩:=(nodes j).1 hj
    change h<l-a at ln;change h<b-r at rn;constructor <;> linarith
  have outside(x:ℝ)(hx:x∉Icc a b):f x=0:=
    supp x (fun y=>hx ⟨al.le.trans y.1,y.2.trans rb.le⟩)
  have osc(x y:ℝ)(H:|x-y|≤h):|f x-f y|≤K*h:=
    (lip x y).trans (mul_le_mul_of_nonneg_left H k0)
  have cost:=nodal_white_L2_error hp (mul_nonneg k0 hp.le) u f seen s no mid outside osc bounded
  refine ⟨nodalWhiteLoad h s f,nodal_white_in_span hp.le s f mid,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact cost.trans_lt en
#print axioms compact_lipschitz_in_position_span
end KiwiLean.R007.Gaussian
