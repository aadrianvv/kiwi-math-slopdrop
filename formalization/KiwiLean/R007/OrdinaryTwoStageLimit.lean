import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Common coefficient from two nested truncations. The inner family
approximates true events by two compact end tests at a fixed soft wall.
The outer family multiplies by the actual scaled soft wall mass and
removes its escape cost. All errors are eventually uniform in the
sequence index, never just pointwise or absolute errors on an
unscaled rare event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Filter Real
open scoped Topology

theorem limit_of_small_approximants (f:ℕ→ℝ)(A:ℕ→ℕ→ℝ)(a:ℕ→ℝ)
    (lim:∀k,Tendsto (A k) atTop (𝓝 (a k)))
    (err:∀ε:ℝ,0<ε→∃ k,∀ᶠ n in atTop,|f n-A k n|≤ε):
    ∃ c:ℝ,Tendsto f atTop (𝓝 c):=by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  obtain ⟨k,hk⟩:=err (ε/4) (by positivity)
  have he:∀ᶠ n in atTop,dist (A k n) (a k)<ε/4 :=
    Metric.tendsto_nhds.mp (lim k) _ (by positivity)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hk.and he)
  refine ⟨N,?_⟩
  intro m hm n hn
  have E := hN m hm
  have F := hN n hn
  have Em:dist (f m) (A k m)≤ε/4:=by simpa only [Real.dist_eq] using E.1
  have Fn:dist (f n) (A k n)≤ε/4:=by simpa only [Real.dist_eq] using F.1
  have P := dist_triangle (f m) (A k m) (a k)
  have Q := dist_triangle (f n) (A k n) (a k)
  have R := dist_triangle (f m) (a k) (f n)
  rw [dist_comm (a k) (f n)] at R
  linarith only [Em,Fn,E.2,F.2,P,Q,R]

/-- Two approximated sequences have the same limit if the actual
compact-test approximants have common limiting coefficients. The
approximants at each finite index need not be equal. -/
theorem common_limit_of_small_approximants
    (f:Bool→ℕ→ℝ)(A:Bool→ℕ→ℕ→ℝ)(a:ℕ→ℝ)
    (lim:∀ i k,Tendsto (A i k) atTop (𝓝 (a k)))
    (err:∀ε:ℝ,0<ε→∃ k,∀ᶠ n in atTop,∀i,|f i n-A i k n|≤ε):
    ∃ c:ℝ,∀i,Tendsto (f i) atTop (𝓝 c):=by
  have E (i:Bool):∀ε:ℝ,0<ε→∃ k,∀ᶠ n in atTop,|f i n-A i k n|≤ε:=by
    intro ε ep
    obtain ⟨k,hk⟩:=err ε ep
    exact ⟨k,hk.mono fun _ h=>h i⟩
  choose c hc using fun i=>limit_of_small_approximants (f i) (A i) a (lim i) (E i)
  have diff:Tendsto (fun n=>f false n-f true n) atTop (𝓝 (0:ℝ)):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨k,hk⟩:=err (ε/4) (by positivity)
    have h0 := Metric.tendsto_nhds.mp (lim false k) (ε/4) (by positivity)
    have h1 := Metric.tendsto_nhds.mp (lim true k) (ε/4) (by positivity)
    filter_upwards [hk,h0,h1] with n H P Q
    have D := abs_sub_le (f false n) (A false k n) (f true n)
    have T := abs_sub_le (A false k n) (a k) (f true n)
    have U := abs_sub_le (a k) (A true k n) (f true n)
    have p0 := H false
    have p1 := H true
    rw [Real.dist_eq] at P Q ⊢
    rw [sub_zero]
    rw [abs_sub_comm (a k) (A true k n),abs_sub_comm (A true k n) (f true n)] at U
    linarith only [D,T,U,p0,p1,P,Q]
  have same := tendsto_nhds_unique ((hc false).sub (hc true)) diff
  refine ⟨c false,?_⟩
  intro i
  cases i
  · exact hc false
  · have eq:c true=c false:=by linarith
    rw [←eq];exact hc true

/-- Two successive choices (a tail tolerance, then the retained
cutoff) are valid even when the second bound is not uniform in the
first choice. -/
theorem choose_two_errors {r:ℕ→ℝ}{s:ℕ→ℕ→ℝ}
    (hr:Tendsto r atTop (𝓝 0)) (hs:∀w,Tendsto (s w) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∃ w j,r w+s w j≤ε:=by
  intro ε ep
  obtain ⟨w,hw⟩:=(hr.eventually (gt_mem_nhds (half_pos ep))).exists
  obtain ⟨j,hj⟩:=((hs w).eventually (gt_mem_nhds (half_pos ep))).exists
  exact ⟨w,j,by linarith⟩

/-- Two nested approximations with a common soft-wall factor.
The inner variable is the probability of the true event under
the actual soft wall (two choices of original test, e.g. zero and
graphical shift). The retained variable is the compact entrance/exit
probability. The target variable is the original unconditioned
probability after persistence power normalization. The wall is the
actual scaled soft-wall mass. -/
theorem common_positive_coefficient_from_caps
    (target:Bool→ℕ→ℝ)(inner:Bool→ℕ→ℕ→ℝ)
    (retained:Bool→ℕ→ℕ→ℕ→ℝ)(r:ℕ→ℕ→ℝ)
    (wall:ℕ→ℕ→ℝ)(w:ℕ→ℝ)
    (retLim:∀i D j,Tendsto (retained i D j) atTop (𝓝 (r D j)))
    (innerErr:∀D (ε:ℝ),0<ε→∃j,∀ᶠ n in atTop,
      ∀i,|inner i D n-retained i D j n|≤ε)
    (wallLim:∀D,Tendsto (wall D) atTop (𝓝 (w D)))
    (escape:∀ε:ℝ,0<ε→∃D,∀ᶠ n in atTop,
      ∀i,|target i n-wall D n*inner i D n|≤ε)
    {floor:ℝ}(fp:0<floor)
    (lower:∀ᶠ n in atTop,floor≤target false n):
    ∃ c:ℝ,0<c ∧ ∀i,Tendsto (target i) atTop (𝓝 c):=by
  choose h hh using fun D=>
    common_limit_of_small_approximants (fun i=>inner i D) (fun i=>retained i D)
      (r D) (fun i j=>retLim i D j) (innerErr D)
  obtain ⟨c,hc⟩ := common_limit_of_small_approximants target
    (fun i D n=>wall D n*inner i D n) (fun D=>w D*h D)
    (fun i D=>(wallLim D).mul (hh D i)) escape
  have C:floor≤c:=le_of_tendsto_of_tendsto tendsto_const_nhds (hc false) lower
  exact ⟨c,fp.trans_le C,hc⟩

#print axioms common_positive_coefficient_from_caps
end KiwiLean.R007.Gaussian
