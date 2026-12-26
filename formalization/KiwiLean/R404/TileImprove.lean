import KiwiLean.R404.TileMobius

/-! An omitted value gives a larger admissible derivative
by taking the square root between two disk automorphisms. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {V : Set Site} {U : Set ℂ} {f g : ℂ → ℂ} {a z : ℂ}

theorem root_slope (op : IsOpen U) (d : DifferentiableOn ℂ g U)
    (sq : ∀ w ∈ U, g w ^ 2 = f w) (hz : z ∈ U) :
    deriv f z = 2*g z*deriv g z := by
  have eq : f =ᶠ[𝓝 z] fun w => g w ^ 2 := (op.eventually_mem hz).mono fun _ m => (sq _ m).symm
  rw [eq.deriv_eq,deriv_fun_pow (d.differentiableAt (op.mem_nhds hz))]
  norm_num

theorem IntoDisk.root (h : IntoDisk U f) (op : IsOpen U) (d : DifferentiableOn ℂ g U)
    (sq : ∀ w ∈ U, g w ^ 2 = f w) : IntoDisk U g := by
  refine ⟨d,?_,?_,?_⟩
  · intro w hw
    have e := mem_ball_zero_iff.mp (h.into hw)
    rw [← sq w hw,norm_pow] at e
    rw [mem_ball_zero_iff]
    nlinarith
  · intro x hx y hy eq
    exact h.inj hx hy (by rw [← sq x hx,← sq y hy,eq])
  intro z hz zero
  exact h.regular z hz (by rw [root_slope op d sq hz,zero,mul_zero])

theorem improve (dom : Domain V) (ok : Candidate (tileRegion V) f)
    (ha : ‖a‖ < 1) (miss : a ∉ f '' tileRegion V) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ t^2 = ‖a‖ ∧
      ∃ s ∈ slopes (tileRegion V), 2*t*s = (1+t^2)*‖deriv f 0‖ := by
  have op : IsOpen (tileRegion V) := isOpen_interior
  have zero := origin dom
  have first := ok.1.compose (mob_into ha) op
  have nz (w) (m : w ∈ tileRegion V) : (mob a ∘ f) w ≠ 0 := by
    intro e
    exact miss ⟨w,m,(mob_into ha).inj (ok.1.into m) (mem_ball_zero_iff.mpr ha)
      (e.trans (mob_self _).symm)⟩
  obtain ⟨g,gd,eq⟩ := holomorphic_root dom first.diff nz
  have mid := first.root op gd eq
  have ht := mem_ball_zero_iff.mp (mid.into zero)
  have size := congrArg norm (eq 0 zero)
  simp only [norm_pow,Function.comp_apply,ok.2,mob,zero_sub,mul_zero,sub_zero,
    div_one,norm_neg] at size
  have endmap : Candidate (tileRegion V) (mob (g 0) ∘ g) :=
    ⟨mid.compose (mob_into ht) op,mob_self _⟩
  refine ⟨‖g 0‖,norm_nonneg _,ht,size,_,⟨_,endmap,rfl⟩,?_⟩
  have ds := congrArg norm (root_slope op gd eq zero)
  rw [deriv_comp _ ((mob_into ha).diff.differentiableAt (isOpen_ball.mem_nhds (ok.1.into zero)))
    (ok.1.diff.differentiableAt (op.mem_nhds zero)),ok.2,norm_mul,mob_origin ha,
    norm_mul,norm_mul,Complex.norm_ofNat,← size] at ds
  rw [deriv_comp _ ((mob_into ht).diff.differentiableAt (isOpen_ball.mem_nhds (mid.into zero)))
    (gd.differentiableAt (op.mem_nhds zero)),norm_mul,mob_at ht]
  have p : 0 < 1-‖g 0‖^2 := by nlinarith [norm_nonneg (g 0)]
  field_simp
  linear_combination -ds

#print axioms improve

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
