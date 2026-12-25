import KiwiLean.R007.ExactMacroReserveDirection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
/-! The area charge in the actual Gaussian packet is a mesh step load,
not the limiting smooth function. Any invisible limiting direction
constructed above still has positive response for all fine meshes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroReserve
open Set Filter MeasureTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Topology

def cellRight (M x:ℝ):ℝ:=(⌈M*x⌉₊:ℝ)/M

theorem cell_bounds {M x:ℝ}(mp:0<M)(xp:0≤x):
    x≤cellRight M x ∧ cellRight M x≤x+1/M:=by
  constructor
  · apply (le_div_iff₀ mp).mpr;simpa only [mul_comm x M] using Nat.le_ceil (M*x)
  · apply (div_le_iff₀ mp).mpr
    calc _ ≤ M*x+1 :=(Nat.ceil_lt_add_one (mul_nonneg mp.le xp)).le
         _ = _ :=by field_simp [mp.ne']

theorem cellSD_bounded {x:ℝ}(p:0<x): |cellSD x|≤1:=by
  rw[abs_of_pos (cell_sd_positive p),physical_sinh_formula p]
  simpa only[continuumSD,ite_true] using
    (continuum_sd_anti (show (0:ℝ)∈Ici 0 by simp) (show x∈Ici 0 from p.le) p.le)

theorem reserve_mesh_coefficient {l u:ℝ}(lp:0<l)
    (M:ℕ→ℝ)(mp:∀n,0<M n)(lim:Tendsto M atTop atTop)(h:Cell l u):
    Tendsto (fun n=>∫x, h x*cellSD (cellRight (M n) x) ∂volume.restrict (Ioo l u))
      atTop (𝓝 ⟪areaLoad l u lp,h⟫):=by
  let μ:=volume.restrict (Ioo l u)
  have st(x:ℝ)(xp:0<x):Tendsto (fun n=>cellRight (M n) x) atTop (𝓝 x):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n=>x+1/M n) atTop (𝓝 x) from by
          simpa only[add_zero] using
            (tendsto_const_nhds (x:=x)).add (tendsto_const_nhds.div_atTop lim : Tendsto (fun n=>(1:ℝ)/M n) atTop (𝓝 0)))
      (fun n=>(cell_bounds (mp n) xp.le).1) (fun n=>(cell_bounds (mp n) xp.le).2)
  have pos:∀ᵐx ∂μ,0<x:=(ae_restrict_mem (μ:=volume) (s:=Ioo l u) measurableSet_Ioo).mono fun _ hx=>lp.trans hx.1
  have int : Integrable (fun x=>‖h x‖) μ:=(MemLp.integrable (by norm_num : (1:ℝ≥0∞)≤2) (Lp.memLp h)).norm
  have H := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n x=>h x*cellSD (cellRight (M n) x)) (f:=fun x=>h x*cellSD x) (fun x=>‖h x‖)
    (fun n=>(Lp.aestronglyMeasurable h).mul ((by unfold cellSD cellRight;fun_prop : Measurable (fun x:ℝ=>cellSD (cellRight (M n) x))).aestronglyMeasurable))
    int (fun n=>?_ ) ?_
  · have eq: ⟪areaLoad l u lp,h⟫=∫x,h x*cellSD x ∂μ:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(physical_mem l u lp).coeFn_toLp] with x hx
      change h x*(areaLoad l u lp x)=_
      change areaLoad l u lp x=cellSD x at hx
      rw[hx]
    rw[eq];exact H
  · filter_upwards [pos] with x xp
    rw[norm_mul,Real.norm_eq_abs (cellSD _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (cellSD_bounded (xp.trans_le (cell_bounds (mp n) xp.le).1))
  · filter_upwards [pos] with x xp
    have d: 1-exp (-x)≠0:=(sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr xp))).ne'
    have cc:ContinuousAt cellSD x:=by unfold cellSD;fun_prop (disch:=assumption)
    exact tendsto_const_nhds.mul (cc.tendsto.comp (st x xp))

theorem positive_finite_response {l u:ℝ}(lp:0<l)(lu:l<u)
    (M:ℕ→ℝ)(mp:∀n,0<M n)(lim:Tendsto M atTop atTop):
    ∃ h:Cell l u, 0<‖h‖ ∧ ⟪oneLoad l u,h⟫=0 ∧ ⟪inverseLoad l u lp,h⟫=0 ∧
      ∀ᶠ n in atTop, ‖h‖^2/2<∫x,h x*cellSD (cellRight (M n) x) ∂volume.restrict (Ioo l u):=by
  obtain ⟨h,hp,h1,h2,h₃⟩:=positive_reserve lp lu
  refine ⟨h,hp,h1,h2,?_⟩
  have H:=reserve_mesh_coefficient lp M mp lim h
  rw[h₃] at H
  exact H.eventually (Ioi_mem_nhds (by nlinarith only[sq_pos_of_pos hp]:‖h‖^2/2<‖h‖^2))

#print axioms positive_finite_response
end KiwiLean.R007.BlockFourier.MacroReserve
