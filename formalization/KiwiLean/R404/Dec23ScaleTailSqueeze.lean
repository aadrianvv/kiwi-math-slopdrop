import KiwiLean.R404.Dec23CofinalMetric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! Multiplicative smooth-tail squeezing. Real rescaling, not pointwise density regularity, removes every hard-cutoff boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric
open scoped Topology

theorem scalar_limit_from_filter_balls {I:Type*} {l:Filter I} [NeBot l] (a:I→ℝ) (e:ℕ→ℝ)
    (ez:Tendsto e atTop (𝓝 0)) (near:∀j:ℕ,0<j→∃b:ℝ,∀ᶠ i in l,|a i-b|≤e j):
    ∃A:ℝ,Tendsto a l (𝓝 A):=by
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε ep
  obtain ⟨j,L,jp⟩:=((ez.eventually (eventually_lt_nhds (show (0:ℝ)<ε/3 by positivity))).and (eventually_gt_atTop (0:ℕ))).exists
  obtain ⟨b,good⟩:=near j jp
  refine ⟨Metric.ball b (ε/3),?_,?_⟩
  · change ∀ᶠ i in l, dist (a i) b<ε/3
    exact good.mono fun i xi=>by rw [Real.dist_eq];exact xi.trans_lt L
  · intro x hx y hy
    exact (dist_triangle x b y).trans_lt (by
      change dist x b<ε/3 at hx
      change dist y b<ε/3 at hy
      rw [dist_comm b y]
      linarith only [hx,hy,ep])

def tailStretch (h:ℕ):ℝ:=1+(h:ℝ)⁻¹
theorem one_le_tailStretch (h:ℕ):1≤tailStretch h:=le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg _))
theorem nat_inv_for_squeeze:Tendsto (fun h:ℕ=>(h:ℝ)⁻¹) atTop (𝓝 0):=
  (tendsto_inv_atTop_zero:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop
theorem tailStretch_tendsto:Tendsto tailStretch atTop (𝓝 1):=by
  change Tendsto (fun h:ℕ=>1+(h:ℝ)⁻¹) atTop (𝓝 1)
  simpa only [add_zero] using nat_inv_for_squeeze.const_add (1:ℝ)

/-- No atomlessness, assumed limit for the hard tail, or preexisting upper tail bound is required. The coarse envelope is supplied by the single h=1 soft test. -/
theorem multiplicative_tail_squeeze {z:ℝ} (z0:0≤z) (a:ℕ→ℝ) (f:ℕ→ℝ→ℝ)
    (soft:∀h:ℕ,0<h→∃L:ℝ,Tendsto (f h) atTop (𝓝 L))
    (sand:∀h:ℕ,0<h→∀ᶠ n:ℕ in atTop,
      f h (n:ℝ)≤a n ∧ a n≤(tailStretch h)^z*f h ((n:ℝ)/tailStretch h)):
    ∃A:ℝ,Tendsto a atTop (𝓝 A):=by
  let c:ℕ→ℝ:=fun h=>if p:0<h then (soft h p).choose else 0
  have C (h:ℕ)(p:0<h):Tendsto (f h) atTop (𝓝 (c h)):=by simpa only [c,dite_eq_left p] using (soft h p).choose_spec
  have lower (h:ℕ)(p:0<h):Tendsto (fun n:ℕ=>f h (n:ℝ)) atTop (𝓝 (c h)):=(C h p).comp tendsto_natCast_atTop_atTop
  have U (h:ℕ)(p:0<h):Tendsto (fun n:ℕ=>(tailStretch h)^z*f h ((n:ℝ)/tailStretch h)) atTop (𝓝 ((tailStretch h)^z*c h)):=by
    have d:0<tailStretch h:=zero_lt_one.trans_le (one_le_tailStretch h)
    have T:Tendsto (fun n:ℕ=>(n:ℝ)/tailStretch h) atTop atTop:=by
      simpa only [div_eq_inv_mul] using (tendsto_const_mul_atTop_of_pos (inv_pos.mpr d)).mpr tendsto_natCast_atTop_atTop
    exact ((C h p).comp T).const_mul _
  let B:=max 1 ((tailStretch 1)^z*c 1+1)
  have BP:0≤B:=zero_le_one.trans (le_max_left _ _)
  have bound:∀ᶠ n:ℕ in atTop,a n≤B:=by
    filter_upwards [sand 1 zero_lt_one,(U 1 zero_lt_one).eventually (eventually_lt_nhds (lt_add_one _))] with n A H
    exact A.2.trans (H.le.trans (le_max_right _ _))
  have cb (h:ℕ)(p:0<h):c h≤B:=le_of_tendsto (lower h p) ((sand h p).and bound|>.mono fun n w=>w.1.1.trans w.2)
  let e:=fun h:ℕ=>((tailStretch h)^z-1)*B+(h:ℝ)⁻¹
  have W:Tendsto (fun h=>(tailStretch h)^z) atTop (𝓝 ((1:ℝ)^z)):=tailStretch_tendsto.rpow_const (Or.inl one_ne_zero)
  have Z:Tendsto e atTop (𝓝 0):=by
    simpa only [e,Real.one_rpow,sub_self,zero_mul,zero_add] using
      ((W.sub_const 1).mul_const B).add nat_inv_for_squeeze
  apply scalar_limit_from_filter_balls a e Z
  intro h hp
  have tol:0<(h:ℝ)⁻¹:=inv_pos.mpr (Nat.cast_pos.mpr hp)
  have growth:0≤(tailStretch h)^z-1:=sub_nonneg.mpr (Real.one_le_rpow (one_le_tailStretch h) z0)
  refine ⟨c h,?_⟩
  filter_upwards [sand h hp,Metric.tendsto_nhds.mp (lower h hp) _ tol,Metric.tendsto_nhds.mp (U h hp) _ tol] with n S L H
  rw [Real.dist_eq] at L H
  have lo:-((h:ℝ)⁻¹)<f h (n:ℝ)-c h:= (abs_lt.mp L).1
  have hi:((tailStretch h)^z*f h ((n:ℝ)/tailStretch h))-(tailStretch h)^z*c h<(h:ℝ)⁻¹:=(abs_lt.mp H).2
  have gp:=mul_le_mul_of_nonneg_left (cb h hp) growth
  dsimp only [e]
  apply abs_le.mpr
  constructor
  · linarith only [lo,S.1,mul_nonneg growth BP]
  · nlinarith only [hi,S.2,gp]

#print axioms multiplicative_tail_squeeze
end KiwiLean.R404.Triangular.RecordCross
end
