import KiwiLean.R404.Dec23CriticalMaxArm
/-! An observable calibrating the normalization of a cluster-area ensemble.
Camia–Conijn–Kiss count with η²/π₁^η(η,1), whose microscopic square annulus
is **not** the single origin hexagon aimed at a Euclidean circle. No equality
between those events, and no identical prefactor, is assumed below.
Instead a finite Euclidean radial shell calibrates the scalar. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

def euclideanVisibleBand (r h:ℝ):Set Config:={ω|EuclideanArm r ω} \ {ω|EuclideanArm h ω}

theorem measurable_euclideanVisibleBand (r h:ℝ):MeasurableSet (euclideanVisibleBand r h):=
  (measurableSet_euclideanArm r).diff (measurableSet_euclideanArm h)

theorem euclideanVisibleBand_price {r h:ℝ} (le:r≤h):
    (siteLaw critical).real (euclideanVisibleBand r h)=diskProb r-diskProb h:=by
  apply measureReal_sdiff _ (measurableSet_euclideanArm h) (measure_ne_top _ _)
  rintro ω ⟨x,hx,H⟩
  exact ⟨x,hx,le.trans H⟩

theorem critical_euclidean_visible_limit {c:ℝ}
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) {u v:ℝ} (up:0<u) (uv:u<v):
    Tendsto (fun R:ℝ=>R^armExponent*(siteLaw critical).real (euclideanVisibleBand (u*R) (v*R))) atTop
      (𝓝 ((u^(-armExponent)-v^(-armExponent))*c)):=by
  have one (w:ℝ) (wp:0<w):Tendsto (fun R:ℝ=>R^armExponent*diskProb (w*R)) atTop (𝓝 (w^(-armExponent)*c)):=by
    have H:=((disk.comp ((tendsto_const_mul_atTop_of_pos wp).mpr tendsto_id)).const_mul (w^(-armExponent)))
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
    change w^(-armExponent)*((w*R)^armExponent*diskProb (w*R))=_
    rw [Real.mul_rpow wp.le rp.le,Real.rpow_neg wp.le]
    field_simp [(Real.rpow_pos_of_pos wp armExponent).ne']
  have H:=(one u up).sub (one v (up.trans uv))
  rw [←sub_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  rw [euclideanVisibleBand_price (mul_le_mul_of_nonneg_right uv.le rp.le),mul_sub]

/-- An independent microscopic normalization is allowed: the only analytic
input beyond R398 is the limiting mean of *one bounded-radius shell* in its
ordinary unmarked area units. The limit of the normalization itself and the
positivity of that shell mean are both outputs. -/
theorem calibrate_unmarked_one_arm {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    {R den:ℕ→ℝ} (large:Tendsto R atTop atTop) {u v K m:ℝ} (up:0<u) (uv:u<v) (Kp:0<K)
    (non:∀ᶠ n in atTop,0<den n)
    (upper:∀ᶠ n in atTop,(R n)^armExponent*den n≤K)
    (observed:Tendsto (fun n=>(siteLaw critical).real (euclideanVisibleBand (u*R n) (v*R n))/den n) atTop (𝓝 m)):
    0<m ∧ Tendsto (fun n=>(R n)^armExponent*den n) atTop
      (𝓝 (((u^(-armExponent)-v^(-armExponent))*c)/m)):=by
  let L:=(u^(-armExponent)-v^(-armExponent))*c
  have Lp:0<L:=mul_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_neg up uv (by norm_num [armExponent]))) hc
  let P:=fun n=>(siteLaw critical).real (euclideanVisibleBand (u*R n) (v*R n))
  have raw:Tendsto (fun n=>(R n)^armExponent*P n) atTop (𝓝 L):=(critical_euclidean_visible_limit disk up uv).comp large
  have bound:L≤K*m:=by
    apply le_of_tendsto_of_tendsto raw (observed.const_mul K)
    filter_upwards [non,upper] with n pos hi
    calc _ = ((R n)^armExponent*den n)*(P n/den n):=by field_simp [pos.ne']
         _ ≤ _:=mul_le_mul_of_nonneg_right hi (div_nonneg measureReal_nonneg pos.le)
  have mp:0<m:=by by_contra! h; exact (not_lt_of_ge (bound.trans (mul_nonpos_of_nonneg_of_nonpos Kp.le h))) Lp
  refine ⟨mp,(raw.div observed mp.ne').congr' ?_⟩
  filter_upwards [non,raw.eventually (eventually_gt_nhds Lp),large.eventually_gt_atTop (0:ℝ)] with n pn pos rp
  have ppos:0<P n:=by by_contra! h;exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg rp.le _) h)) pos
  change ((R n)^armExponent*P n)/(P n/den n)=_
  field_simp [ppos.ne',pn.ne']

#print axioms euclideanVisibleBand_price
#print axioms critical_euclidean_visible_limit
#print axioms calibrate_unmarked_one_arm
end KiwiLean.R404.Triangular.RecordCross
end
