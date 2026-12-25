import KiwiLean.R398.PeelCoordinate
import KiwiLean.R398.ArmRadius
/-! # Exact conformal scale of a smooth exhaustion of the source board
Rather than replacing a general chart by a disk, the intended remote replica
can exhaust the very same physical chart. Its inner core has an exact radius. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Complex Metric KiwiLean.R404.Triangular
def conformalCore {V:Set Site} (D:DiskMap V) (t:ℝ) : Set ℂ := D.map '' ball 0 t
theorem conformal_core_radius {V:Set Site} (D:DiskMap V) {t:ℝ} (tp:0<t) (small:t≤1) :
    crad (conformalCore D t)=t*radius V:=by
  let rates:={r:ℝ | ∃ f:ℂ→ℂ,f 0=0 ∧ DifferentiableOn ℂ f (ball 0 1) ∧
      MapsTo f (ball 0 1) (conformalCore D t) ∧ ‖deriv f 0‖=r}
  change sSup rates=t*radius V
  have inv: MapsTo D.project (conformalCore D t) (ball 0 t):=by
    rintro z ⟨v,hv,rfl⟩
    rwa [D.left (ball_subset_closedBall ((ball_subset_ball small) hv))]
  have cover: conformalCore D t⊆tileRegion V:=by
    rintro z ⟨v,hv,rfl⟩;exact D.into ((ball_subset_ball small) hv)
  have scales: MapsTo (fun z:ℂ=>(t:ℂ)*z) (ball 0 1) (ball 0 t) := by
    intro z h;rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp]
    exact mul_lt_of_lt_one_right tp (mem_ball_zero_iff.mp h)
  have deriv:HasDerivAt (fun z:ℂ=>D.map ((t:ℂ)*z)) ((radius V:ℂ)*(t:ℂ)) 0 := by
    have dd:=D.differentiable.hasDerivAt
    rw [D.deriv_map] at dd
    simpa only [mul_zero,mul_one,Function.comp_def] using
      ((show HasDerivAt D.map (radius V:ℂ) ((t:ℂ)*0) by simpa only [mul_zero] using dd).comp 0
         ((hasDerivAt_id' (0:ℂ)).const_mul (t:ℂ)))
  have mem:t*radius V∈rates:=by
    refine ⟨fun z=>D.map ((t:ℂ)*z),by simpa only [mul_zero] using D.zero,
      D.regular.1.comp (differentiableOn_const _ |>.mul differentiableOn_id)
        ((fun _ h=>(ball_subset_ball small) (scales h))),fun z hz=>⟨_,scales hz,rfl⟩,?_⟩
    rw [deriv.deriv,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos D.pos,abs_of_pos tp,mul_comm]
  apply IsGreatest.csSup_eq
  refine ⟨mem,?_⟩
  rintro r ⟨f,zero,diff,sub,eq⟩
  have comp: DifferentiableOn ℂ (D.project∘f) (ball 0 1) := D.back.1.comp diff (fun _ hz=>cover (sub hz))
  have stay: MapsTo (D.project∘f) (ball 0 1) (closedBall ((D.project∘f) 0) t) := by
    rw [Function.comp_apply,zero,D.back_zero];exact fun _ hz=>ball_subset_closedBall (inv (sub hz))
  have cap:=Complex.norm_deriv_le_div_of_mapsTo_ball comp stay zero_lt_one
  have back:DifferentiableAt ℂ D.project (f 0):=by rw [zero];exact D.back_differentiable
  have f':=diff.differentiableAt (ball_mem_nhds _ zero_lt_one)
  rw [(back.hasDerivAt.comp 0 f'.hasDerivAt).deriv,zero,D.deriv_project,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos D.pos,eq,div_one] at cap
  exact (inv_mul_le_iff₀ D.pos).mp cap |>.trans_eq (mul_comm ..)
#print axioms conformal_core_radius
end KiwiLean.R398.Arm.Transform.Stop.Peel
