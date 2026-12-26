import KiwiLean.S0003.GreenSoftSupport
import KiwiLean.S0003.StarDirectionCore
/-! An actual smooth majorizing radius for the union of translated and shrunk
closed balls. The soft maximum costs δ² log(card), and the angular cost is δB.
The ball-containment inequality here is exact, with no Taylor remainder. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Metric
open scoped RealInnerProductSpace ContDiff Topology
variable {ι H:Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem soft_vector_contDiff (t:ℝ) (Y:ι→H):ContDiff ℝ ∞ (softVectorSupport t Y):=by
  have sm (i:ι):ContDiff ℝ ∞ (fun x:H=>⟪x,Y i⟫):=contDiff_id.inner ℝ contDiff_const
  have es:ContDiff ℝ ∞ (fun x:H=>∑i,exp (⟪x,Y i⟫/t)):=ContDiff.sum (fun i _=>((sm i).div_const t).exp)
  exact contDiff_const.mul (es.log (fun x=>(softSupport_sum_pos t (fun i=>⟪x,Y i⟫)).ne'))

def softStarRadius (δ ζ:ℝ) (Y:ι→H) (e:H):ℝ:=1+δ*(softVectorSupport δ Y e-ζ)

theorem softStarRadius_contDiff (δ ζ:ℝ) (Y:ι→H):ContDiff ℝ ∞ (softStarRadius δ ζ Y):=
  contDiff_const.add (contDiff_const.mul ((soft_vector_contDiff δ Y).sub contDiff_const))

theorem softStarRadius_gradient {δ B:ℝ} (dp:0<δ) (ζ:ℝ) (Y:ι→H) (bd:∀i,‖Y i‖≤B) (e:H):
    ‖fderiv ℝ (softStarRadius δ ζ Y) e‖≤δ*B:=by
  have hd:=((soft_vector_contDiff δ Y).differentiable (by norm_num) e).hasFDerivAt
  have raw:=((hd.sub_const ζ).const_mul δ).const_add 1
  change ‖fderiv ℝ (fun x=>1+δ*(softVectorSupport δ Y x-ζ)) e‖≤_
  rw [raw.fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos dp]
  exact mul_le_mul_of_nonneg_left (softVectorSupport_gradient_bound δ B Y dp e bd) dp.le

theorem softStarRadius_limits {δ B:ℝ} (dp:0<δ) (ζ:ℝ) (Y:ι→H) (bd:∀i,‖Y i‖≤B)
    {e:H} (unit:‖e‖=1) :
    1+δ*(-B-ζ)≤softStarRadius δ ζ Y e ∧
    softStarRadius δ ζ Y e≤1+δ*(B+δ*log (Fintype.card ι)-ζ):=by
  have b (i:ι):|⟪e,Y i⟫|≤B:=by
    have h:=abs_real_inner_le_norm e (Y i)
    rw [unit,one_mul] at h
    exact h.trans (bd i)
  obtain ⟨i⟩:=‹Nonempty ι›
  have l:=((abs_le.mp (b i)).1).trans (softSupport_lower δ (fun j=>⟪e,Y j⟫) dp i)
  have u:=softSupport_upper δ (fun j=>⟪e,Y j⟫) B dp (fun j=>(abs_le.mp (b j)).2)
  change 1+δ*(-B-ζ)≤1+δ*(softSupport δ (fun j=>⟪e,Y j⟫)-ζ) ∧ _
  exact ⟨by gcongr,by dsimp only [softStarRadius,softVectorSupport];gcongr⟩

omit [Nonempty ι] in
theorem softStarRadius_covers {δ:ℝ} (dp:0<δ) (ζ:ℝ) (Y:ι→H) {x:H}
    (mem:x∈⋃i,closedBall (δ • Y i) (1-ζ*δ)) :
    x=0 ∨ ‖x‖≤softStarRadius δ ζ Y (starDirection x):=by
  by_cases hx:x=0
  · exact Or.inl hx
  right
  rcases mem_iUnion.mp mem with ⟨i,hi⟩
  let e:=starDirection x
  have un:‖e‖=1:=star_direction_norm hx
  have eval:⟪e,x⟫=‖x‖:=by
    rw [show e=‖x‖⁻¹ • x from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hx]
  have high:⟪e,x-δ • Y i⟫≤1-ζ*δ:=by
    have u:⟪e,x-δ • Y i⟫≤‖x-δ • Y i‖:=by
      have b:=abs_real_inner_le_norm e (x-δ • Y i)
      rw [un,one_mul] at b
      exact (le_abs_self _).trans b
    exact u.trans (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hi)
  rw [inner_sub_right,real_inner_smul_right,eval] at high
  have lower:=mul_le_mul_of_nonneg_left (softSupport_lower δ (fun i=>⟪e,Y i⟫) dp i) dp.le
  change ‖x‖≤1+δ*(softSupport δ (fun i=>⟪e,Y i⟫)-ζ)
  linarith

#print axioms softStarRadius_covers
#print axioms softStarRadius_gradient
end KiwiLean.S0003
