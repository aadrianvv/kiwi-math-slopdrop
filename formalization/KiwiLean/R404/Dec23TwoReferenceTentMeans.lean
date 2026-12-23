import KiwiLean.R404.Dec23OrdinaryTentMean
import KiwiLean.R404.Dec23AnchoredAreaTemplate
/-! Reduction of every strictly nonzero volume tilt to the two ordinary
signed reference states. Only scalar continuous test functionals at the
anchors are required. No analytic continuation in probability, universality
of a noncritical exponent, or macroscopic density is postulated. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory
open scoped ENNReal Topology

def SignedReferenceTentMeans (s:ℝ):Prop:=
  ∀ c v:ℝ,0<c→0<v→∃ I:ℝ,∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop→
    Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 s)→
    Tendsto (fun n=>(m n:ℝ)^(5/91:ℝ)*(∫ω,referenceAreaTemplate (m n) c v ω ∂siteLaw (p n))) atTop (𝓝 I)

theorem normalized_anchor_error {c v:ℝ}(cp:0<c)(_vp:0<v):
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*(((1+2*v)/v)*(1/(anchorVolume c n:ℝ)))) atTop (𝓝 0):=by
  have H:=(normalized_tent_rounding cp).const_mul (((1+2*v)/v)/2)
  rw [mul_zero] at H
  apply H.congr
  intro n
  change (((1+2*v)/v)/2)*((n:ℝ)^(5/91:ℝ)*(2/(anchorVolume c n:ℝ)))=_
  ring

theorem ordinary_tent_at_signed_anchor {s x c:ℝ}(cp:0<c)(eq:x*c^(36/91:ℝ)=s)
    (raw:SignedReferenceTentMeans s){h:ℕ}(hp:0<h):Nonempty (OrdinaryTentMean x h):=by
  let v:=positiveTentWidth h
  have vp:0<v:=by dsimp only [v,positiveTentWidth];positivity
  obtain ⟨I,anchor⟩:=raw c v cp vp
  refine ⟨I/c^(5/91:ℝ),?_⟩
  intro m p mg arg
  let M:=fun i=>anchorVolume c (m i)
  have Mg:Tendsto M atTop atTop:=(anchorVolume_grows cp).comp mg
  have ang:Tendsto (fun i=>leadingArgument (M i) (p i)) atTop (𝓝 s):=
    eq ▸ anchorVolume_argument cp m p mg arg
  let val:=fun i=>∫ω,referenceAreaTemplate (M i) c v ω ∂siteLaw (p i)
  have H:Tendsto (fun i=>(M i:ℝ)^(5/91:ℝ)*val i) atTop (𝓝 I):=anchor M p Mg ang
  have fac:Tendsto (fun i=>((M i:ℝ)/(m i:ℝ))^(5/91:ℝ)) atTop (𝓝 (c^(5/91:ℝ))):=
    ((anchorVolume_ratio cp).comp mg).rpow_const (Or.inl cp.ne')
  have calibrated:Tendsto (fun i=>(m i:ℝ)^(5/91:ℝ)*val i) atTop (𝓝 (I/c^(5/91:ℝ))):=by
    apply (H.div fac (Real.rpow_pos_of_pos cp _).ne').congr'
    filter_upwards [mg.eventually_gt_atTop 0,Mg.eventually_gt_atTop 0] with i mp Mp
    have mpos:0<(m i:ℝ):=Nat.cast_pos.mpr mp
    have Mpos:0<(M i:ℝ):=Nat.cast_pos.mpr Mp
    change ((M i:ℝ)^(5/91:ℝ)*val i)/((M i:ℝ)/(m i:ℝ))^(5/91:ℝ)=_
    rw [Real.div_rpow Mpos.le mpos.le]
    field_simp [(Real.rpow_pos_of_pos mpos (5/91:ℝ)).ne',(Real.rpow_pos_of_pos Mpos (5/91:ℝ)).ne']
  apply calibrated.congr_dist
  apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ ((normalized_anchor_error (v:=v) cp vp).comp mg)
  filter_upwards [mg.eventually_gt_atTop 0,Mg.eventually_gt_atTop 0] with i mp Mp
  rw [Real.dist_eq]
  change |(m i:ℝ)^(5/91:ℝ)*val i-(m i:ℝ)^(5/91:ℝ)*(∫ω,areaTemplate (m i) v ω ∂siteLaw (p i))|≤_
  rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_mul_of_nonneg_left (anchor_template_integral cp vp mp Mp (p i)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem all_real_tent_means_from_two_signed_states
    (zero:∀h:ℕ,0<h→Nonempty (OrdinaryTentMean 0 h))
    (plus:SignedReferenceTentMeans 1)(minus:SignedReferenceTentMeans (-1)):
    ∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryTentMean x h):=by
  intro x h hp
  by_cases z:x=0
  · exact z ▸ zero h hp
  obtain ⟨c,cp,eq⟩:=signed_volume_unit z
  apply ordinary_tent_at_signed_anchor cp eq _ hp
  split <;> first | exact plus | exact minus

#print axioms ordinary_tent_at_signed_anchor
#print axioms all_real_tent_means_from_two_signed_states
end KiwiLean.R404.Triangular.RecordCross
end
