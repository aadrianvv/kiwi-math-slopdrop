import KiwiLean.S0006.SaturatedGauge
import KiwiLean.S0006.AnalyticBoundary

/-! Regular real-analytic starbody corresponding to the bounded latitude
perturbation, with an explicit polynomial defining function. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def satBody (α : ℝ) (m : ℕ) (e : E) : Set E :=
  {x | satGauge α m (axial e) x ≤ 1}

lemma axial_norm_bound (e : E) (he : ‖e‖=1) (x : E) : (axial e x)^2 ≤ ‖x‖^2 := by
  nlinarith [norm_decompose e he x,sq_nonneg ‖transverse e x‖]

noncomputable def satPolyBase (α : ℝ) (m : ℕ) (e x : E) : ℝ :=
  (1-α/(m:ℝ))*(‖x‖^2)^m+(α/(m:ℝ))*(‖x‖^2-(axial e x)^2)^m

noncomputable def satBoundaryPoly (α : ℝ) (m : ℕ) (e x : E) : ℝ :=
  ‖x‖^2*(satPolyBase α m e x)^2-((‖x‖^2)^m)^2

lemma satPoly_analytic (α : ℝ) (m : ℕ) (e x : E) : AnalyticAt ℝ (satBoundaryPoly α m e) x := by
  have hn : AnalyticAt ℝ (fun y : E => ‖y‖^2) x := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact ((innerSL ℝ (E:=E)).analyticAt_bilinear (x,x)).comp₂ analyticAt_id analyticAt_id
  have ha : AnalyticAt ℝ (fun y : E => axial e y) x := (innerSL ℝ e).analyticAt x
  have hb : AnalyticAt ℝ (satPolyBase α m e) x :=
    ((analyticAt_const (v:=1-α/(m:ℝ))).mul (hn.pow m)).add
      ((analyticAt_const (v:=α/(m:ℝ))).mul ((hn.sub (ha.pow 2)).pow m))
  exact (hn.mul (hb.pow 2)).sub ((hn.pow m).pow 2)

lemma satPoly_base_relation (α : ℝ) (m : ℕ) (e x : E) (hx : x≠0) :
    satPolyBase α m e x = (‖x‖^2)^m*(1-satLatitude α m (axial e x/‖x‖)) := by
  have hn := norm_ne_zero_iff.mpr hx
  have heq : 1-(axial e x/‖x‖)^2 = (‖x‖^2-(axial e x)^2)/‖x‖^2 := by field_simp [hn]
  rw [satLatitude,heq,div_pow,satPolyBase]
  have hp : (‖x‖^2)^m≠0 := by positivity
  let c := α/(m:ℝ)
  change (1-c)*(‖x‖^2)^m+c*(‖x‖^2-(axial e x)^2)^m = (‖x‖^2)^m*(1-c*(1-(‖x‖^2-(axial e x)^2)^m/(‖x‖^2)^m))
  field_simp [hp]
  ring

lemma satPoly_relation (α : ℝ) (m : ℕ) (e x : E) (hx : x≠0) :
    satBoundaryPoly α m e x = ((‖x‖^2)^m)^2*((satGauge α m (axial e) x)^2-1) := by
  rw [satBoundaryPoly,satPoly_base_relation α m e x hx,satGauge]
  ring

lemma satBody_poly_iff (α : ℝ) (ha : 0 ≤ α) (m : ℕ) (hm : 0 < m)
    (hε : α/(m:ℝ)<1) (e x : E) (he : ‖e‖=1) :
    x ∈ satBody α m e ↔ satBoundaryPoly α m e x ≤ 0 := by
  by_cases hx : x=0
  · subst x
    simp [satBody,satBoundaryPoly,satPolyBase,zero_pow hm.ne']
  have hb := (satGauge_bounds α ha m (axial e) (axial_norm_bound e he) x).1
  have hg : 0 ≤ satGauge α m (axial e) x := (mul_nonneg (sub_nonneg.mpr hε.le) (norm_nonneg x)).trans hb
  have hpos : 0 < ((‖x‖^2)^m)^2 := by positivity
  rw [satPoly_relation α m e x hx]
  change satGauge α m (axial e) x ≤ 1 ↔ _
  constructor
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by nlinarith [pow_le_pow_left₀ hg h 2])
  · intro h
    by_contra! hbad
    have hp : 0 < (satGauge α m (axial e) x)^2-1 := by nlinarith [pow_lt_pow_left₀ hbad zero_le_one (by decide : 2≠0)]
    exact (not_lt_of_ge h) (mul_pos hpos hp)

theorem satBody_closed (α : ℝ) (ha : 0 ≤ α) (m : ℕ) (hm : 0 < m)
    (hε : α/(m:ℝ)<1) (e : E) (he : ‖e‖=1) : IsClosed (satBody α m e) := by
  have hset : satBody α m e = {x | satBoundaryPoly α m e x ≤ 0} := by
    ext x; exact satBody_poly_iff α ha m hm hε e x he
  rw [hset]
  exact isClosed_le (continuous_iff_continuousAt.2 (fun x => (satPoly_analytic α m e x).continuousAt)) continuous_const

theorem satBody_ball_subset (α : ℝ) (ha : 0 ≤ α) (m : ℕ) (e : E) (he : ‖e‖=1) :
    closedBall (0:E) 1 ⊆ satBody α m e := by
  intro x hx
  have hn : ‖x‖≤1 := by simpa [mem_closedBall,dist_zero_right] using hx
  exact ((satGauge_bounds α ha m (axial e) (axial_norm_bound e he) x).2).trans hn

theorem satBody_subset_outer (α : ℝ) (ha : 0 ≤ α) (m : ℕ) (hε : α/(m:ℝ)<1)
    (e : E) (he : ‖e‖=1) : satBody α m e ⊆ closedBall (0:E) (1-α/(m:ℝ))⁻¹ := by
  intro x hx
  have h := (satGauge_bounds α ha m (axial e) (axial_norm_bound e he) x).1.trans hx
  rw [mem_closedBall,dist_zero_right,← one_div,le_div_iff₀ (sub_pos.mpr hε)]
  linarith

theorem satBody_compact [ProperSpace E] (α : ℝ) (ha : 0 ≤ α) (m : ℕ) (hm : 0<m)
    (hε : α/(m:ℝ)<1) (e : E) (he : ‖e‖=1) : IsCompact (satBody α m e) :=
  (isCompact_closedBall _ _).of_isClosed_subset (satBody_closed α ha m hm hε e he)
    (satBody_subset_outer α ha m hε e he)

theorem satBody_symmetric (α : ℝ) (m : ℕ) (e x : E) : x ∈ satBody α m e ↔ -x ∈ satBody α m e := by
  simp [satBody,satGauge,satLatitude,neg_div]

theorem satBody_star (α : ℝ) (m : ℕ) (e : E) : StarConvex ℝ (0:E) (satBody α m e) := by
  intro x hx a b ha hb hab
  change satGauge α m (axial e) x ≤ 1 at hx
  change satGauge α m (axial e) (a • (0:E)+b • x) ≤ 1
  rw [smul_zero,zero_add,satGauge_smul α m (axial e) x b hb]
  nlinarith [mul_le_mul_of_nonneg_left hx hb]

noncomputable def satRadius (α : ℝ) (m : ℕ) (e : E) (u : sphere (0:E) 1) : ℝ :=
    (1-satLatitude α m (axial e u))⁻¹

lemma satRadius_denom_pos (α : ℝ) (ha : 0≤α) (m : ℕ) (hε : α/(m:ℝ)<1)
    (e : E) (he : ‖e‖=1) (u : sphere (0:E) 1) : 0 < 1-satLatitude α m (axial e u) := by
  have hu : ‖(u:E)‖=1 := by simp
  have hh := axial_norm_bound e he (u:E)
  rw [hu,one_pow] at hh
  have hp := (satLatitude_bounds α ha m hh).2
  linarith

theorem satRadius_pos (α : ℝ) (ha : 0≤α) (m : ℕ) (hε : α/(m:ℝ)<1)
    (e : E) (he : ‖e‖=1) (u : sphere (0:E) 1) : 0 < satRadius α m e u :=
  inv_pos.mpr (satRadius_denom_pos α ha m hε e he u)

theorem satRadius_continuous (α : ℝ) (ha : 0≤α) (m : ℕ) (hε : α/(m:ℝ)<1)
    (e : E) (he : ‖e‖=1) : Continuous (satRadius α m e) := by
  have hx : Continuous (fun u : sphere (0:E) 1 => axial e (u:E)) := continuous_const.inner continuous_subtype_val
  have H : Continuous (fun u : sphere (0:E) 1 => satLatitude α m (axial e u)) := by
    unfold satLatitude
    fun_prop
  exact (continuous_const.sub H).inv₀ (fun u => (satRadius_denom_pos α ha m hε e he u).ne')

theorem satBody_radial (α : ℝ) (ha : 0≤α) (m : ℕ) (hε : α/(m:ℝ)<1)
    (e : E) (he : ‖e‖=1) (u : sphere (0:E) 1) (t : ℝ) (ht : 0≤t) :
    t • (u:E) ∈ satBody α m e ↔ t ≤ satRadius α m e u := by
  have hu : ‖(u:E)‖=1 := by simp
  change satGauge α m (axial e) (t • (u:E)) ≤ 1 ↔ _
  rw [satGauge_smul α m (axial e) u t ht]
  simp only [satGauge,hu,div_one,one_mul,satRadius,← one_div,le_div_iff₀ (satRadius_denom_pos α ha m hε e he u)]

lemma satPoly_eq_gauge (α : ℝ) (ha : 0≤α) (m : ℕ) (hε : α/(m:ℝ)<1) (e x : E) (he : ‖e‖=1) (hx : x≠0) :
    satBoundaryPoly α m e x=0 ↔ satGauge α m (axial e) x=1 := by
  rw [satPoly_relation α m e x hx,mul_eq_zero]
  have hpos : 0 < ((‖x‖^2)^m)^2 := by positivity
  simp only [hpos.ne',false_or,sub_eq_zero]
  have hg := (satGauge_bounds α ha m (axial e) (axial_norm_bound e he) x).1
  have hg' : 0 ≤ satGauge α m (axial e) x := (mul_nonneg (sub_nonneg.mpr hε.le) (norm_nonneg x)).trans hg
  rw [← sq_eq_sq₀ hg' zero_le_one,one_pow]

theorem satBody_frontier (α : ℝ) (ha : 0≤α) (m : ℕ) (hm : 0<m) (hε : α/(m:ℝ)<1)
    (e : E) (he : ‖e‖=1) :
    frontier (satBody α m e) = {x : E | x≠0 ∧ satBoundaryPoly α m e x=0} := by
  rw [frontier,(satBody_closed α ha m hm hε e he).closure_eq]
  ext x
  constructor
  · rintro ⟨hx,hint⟩
    have hx0 : x≠0 := by
      intro hx'; subst x
      exact hint (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one)
        (ball_subset_closedBall.trans (satBody_ball_subset α ha m e he))))
    have hp := (satBody_poly_iff α ha m hm hε e x he).mp hx
    refine ⟨hx0,le_antisymm hp ?_⟩
    by_contra! hneg
    apply hint
    have hopen : IsOpen {v : E | satBoundaryPoly α m e v < 0} :=
      isOpen_lt (continuous_iff_continuousAt.2 (fun v => (satPoly_analytic α m e v).continuousAt)) continuous_const
    exact interior_maximal (fun v hv => (satBody_poly_iff α ha m hm hε e v he).mpr hv.le) hopen hneg
  · rintro ⟨hx0,hpoly⟩
    refine ⟨(satBody_poly_iff α ha m hm hε e x he).mpr hpoly.le,?_⟩
    intro hint
    obtain ⟨ε,hε',hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hn := norm_pos_iff.mpr hx0
    let t := 1+ε/(2*‖x‖)
    have ht : 1<t := by dsimp [t]; exact lt_add_of_pos_right _ (div_pos hε' (by positivity))
    have hdist : dist (t • x) x < ε := by
      rw [dist_eq_norm,show t • x-x=(t-1) • x by rw [sub_smul,one_smul],
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
      dsimp [t]
      have h' : (1+ε/(2*‖x‖)-1)*‖x‖=ε/2 := by field_simp [hn.ne']; ring
      linarith
    have hs : satGauge α m (axial e) (t • x) ≤ 1 := hball hdist
    rw [satGauge_smul α m (axial e) x t (by linarith), (satPoly_eq_gauge α ha m hε e x he hx0).mp hpoly,mul_one] at hs
    linarith

lemma satPoly_radial (α : ℝ) (m : ℕ) (e x : E) (t : ℝ) :
    satBoundaryPoly α m e (t • x) = t^(4*m+2)*(‖x‖^2*(satPolyBase α m e x)^2)-
      t^(4*m)*((‖x‖^2)^m)^2 := by
  have hnorm : ‖t • x‖^2=t^2*‖x‖^2 := by simp [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hax : (axial e (t • x))^2=t^2*(axial e x)^2 := by simp [map_smul,smul_eq_mul,mul_pow]
  have hbase : satPolyBase α m e (t • x)=(t^2)^m*satPolyBase α m e x := by
    rw [satPolyBase,hnorm,hax,← mul_sub,mul_pow,mul_pow,satPolyBase]
    ring
  rw [satBoundaryPoly,hnorm,hbase]
  simp only [mul_pow]
  have heq : ((t^2)^m)^2=t^(4*m) := by rw [← pow_mul,← pow_mul]; congr 1; omega
  rw [heq,pow_add]
  ring

lemma satBoundary_regular (α : ℝ) (m : ℕ) (e x : E) (_hx : x≠0) (hpoly : satBoundaryPoly α m e x=0) :
    fderiv ℝ (satBoundaryPoly α m e) x x = 2*((‖x‖^2)^m)^2 := by
  have hA : ‖x‖^2*(satPolyBase α m e x)^2=((‖x‖^2)^m)^2 := by
    unfold satBoundaryPoly at hpoly; linarith
  have hp : HasDerivAt (fun t : ℝ => satBoundaryPoly α m e (t • x)) (2*((‖x‖^2)^m)^2) 1 := by
    simp_rw [satPoly_radial,hA]
    have h := HasDerivAt.sub (((hasDerivAt_id' (1:ℝ)).pow (4*m+2)).mul_const (((‖x‖^2)^m)^2))
      (((hasDerivAt_id' (1:ℝ)).pow (4*m)).mul_const (((‖x‖^2)^m)^2))
    convert h using 1
    norm_num
    ring
  have h' := (satPoly_analytic α m e x).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have hc := (show HasFDerivAt (satBoundaryPoly α m e) (fderiv ℝ (satBoundaryPoly α m e) x) ((1:ℝ) • x) by simpa using h').comp_hasDerivAt (1:ℝ) hline
  exact hc.unique hp

theorem satBody_analytic (α : ℝ) (ha : 0≤α) (m : ℕ) (hm : 0<m) (hε : α/(m:ℝ)<1)
    (e : E) (he : ‖e‖=1) :
    IsOpen ({0}ᶜ : Set E) ∧ frontier (satBody α m e) = ({0}ᶜ : Set E) ∩ (satBoundaryPoly α m e) ⁻¹' ({0}:Set ℝ) ∧
    ∀ x ∈ frontier (satBody α m e), AnalyticAt ℝ (satBoundaryPoly α m e) x ∧ Function.Surjective (fderiv ℝ (satBoundaryPoly α m e) x) := by
  refine ⟨isClosed_singleton.isOpen_compl,?_ ,?_⟩
  · rw [satBody_frontier α ha m hm hε e he]; rfl
  · intro x hx
    rw [satBody_frontier α ha m hm hε e he] at hx
    obtain ⟨hx0,hpoly⟩ := hx
    refine ⟨satPoly_analytic α m e x,?_⟩
    intro z
    refine ⟨(z/(2*((‖x‖^2)^m)^2)) • x,?_⟩
    rw [map_smul,smul_eq_mul,satBoundary_regular α m e x hx0 hpoly,
      div_mul_cancel₀ _ (by have := norm_pos_iff.mpr hx0; positivity)]

end KiwiLean.S0006
