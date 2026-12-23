import KiwiLean.R404.Dec23GPSCenteredDeveloping
import KiwiLean.R404.Dec23GPSAlternatingMetric
import KiwiLean.R404.Dec23GPSLocalTileCount

/-! The exact discrete GPS approximation: a *single-site*, unmarked
two-field developing four-arm bound controls the actual entire signed
compact-state trajectory. Uniformity over all tested quads, sites and
both time directions is derived here, not assumed. Cutoffs may be any
spatial grid of importance annuli containing all truly local k-pivots. -/
noncomputable section
open Real Set Filter Metric MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSQuad GPSCutoff GPSLocal

private theorem local_q_T (r T : ℝ) (hr : 0≤r) (ht : 0≤T) :
    (activatedBias r T hr ht).val≤T*r := by
  change 1-Real.exp (-(r*T))≤T*r
  linarith only [Real.add_one_le_exp (-(r*T))]

theorem angular_quad_price (Q : Quad Plane) : ∃ K : ℝ,0<K ∧
    ∀ {R T rate b : ℝ} (rp : 0<R) (_r1 : 1≤R) (hr : 0≤rate) (hT : 0≤T) (t : ℕ) (keep : Config→Set Site),
    let q := activatedBias rate T hr hT
    0≤b → (∀i∈around rp Q, R^(5/4:ℝ)*((siteLaw half).prod (siteLaw q)).real (angularRisk i t keep)≤b) →
      q.val*(∑i : around rp Q,((siteLaw half).prod (siteLaw q)).real (angularRisk i t keep))≤K*T*(rate*R^(3/4:ℝ))*b := by
  obtain ⟨K,pos,ck⟩ := quad_mesh_count Q
  refine ⟨K,pos,?_⟩
  intro R T rate b rp r1 hr hT t keep q non h
  have P := Real.rpow_pos_of_pos rp (5/4:ℝ)
  have bd (i : around rp Q) :
      ((siteLaw half).prod (siteLaw q)).real (angularRisk i.val t keep)≤b/R^(5/4:ℝ) :=
    (le_div_iff₀ P).mpr (by simpa only [mul_comm] using h i i.prop)
  have sum_bd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bd i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at sum_bd
  have S := sum_bd.trans (mul_le_mul_of_nonneg_right (ck rp r1) (div_nonneg non P.le))
  have E : R^(3/4:ℝ)*R^(5/4:ℝ) = R^2 := by rw [←Real.rpow_add rp];norm_num
  have lower := mul_le_mul (local_q_T rate T hr hT) S (Finset.sum_nonneg (fun _ _ => measureReal_nonneg)) (mul_nonneg hT hr)
  apply lower.trans_eq
  rw [← E]; field_simp <;> ring


theorem window_of_one_point (d : Set (Quad Plane)) (hd : Dense d) {δ : ℝ} (dp : 0<δ)
    {T M : ℝ} (non : 0≤T) (M0 : 0≤M)
    {rate : ℝ→ℝ} (rate0 : ∀R,0≤rate R)
    (rate_bound : ∀ᶠ R in atTop, rate R*R^(3/4:ℝ)≤M)
    (keep : ℝ→ℝ→Config→Set Site) (meas : ∀e R i, MeasurableSet {w | i∈keep e R w})
    (includes : ∀e>0, ∀ᶠ R in atTop, ∀i w, physicalArms i (microRadius e R) w → i∈keep e R w)
    (one : ∀r>0,∀b>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,
      R^(5/4:ℝ)*originRisk (microRadius e R) (macroRadius r R) (activatedBias (rate R) T (rate0 R) non)≤b) :
    ∀ε>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,∀rp:0<R,
      markLaw.real {m|∃s∈Icc (-T) T, δ≤dist (encode R rp (process (rate R) (rate0 R) m s))
        (encode R rp (signedCut (rate R) (rate0 R) (keep e R) m s))}≤ε := by
  obtain ⟨G,r,rad,bound⟩:=signed_window_alternating_bound d hd dp
  choose K pos Kb using (fun g : G => angular_quad_price g.val.val.2)
  let A := ∑g : G,2*K g*T*M
  have nn : 0≤A := Finset.sum_nonneg (fun g _ => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pos g).le) non) M0)
  intro ε hp
  let b := ε/(A+1)
  have bn : 0<b := div_pos hp (by linarith only [nn])
  filter_upwards [Filter.eventually_all.mpr (fun g : G => one _ (rad g.val) b bn), self_mem_nhdsWithin] with e laws ep
  have ep' : 0<e := ep
  filter_upwards [bound,Filter.eventually_all.mpr laws,includes e ep',rate_bound,eventually_ge_atTop (1:ℝ)] with R HB H inc rb r1 rp
  refine (HB rp (rate0 R) non (keep e R) (meas e R)).trans ?_
  let q := activatedBias (rate R) T (rate0 R) non
  have step (g : G) := Kb g rp r1 (rate0 R) non (macroRadius (r g.val) R) (keep e R) bn.le (fun i _ =>
    (mul_le_mul_of_nonneg_left (origin_domination (t:=macroRadius (r g.val) R) q (inc i)) (Real.rpow_nonneg rp.le _)).trans (H g))
  have quad (g : G) : 2*q.val*(∑i : around rp g.val.val.2,
      ((siteLaw half).prod (siteLaw q)).real (angularRisk i (macroRadius (r g.val) R) (keep e R)))≤(2*K g*T*M)*b := by
    have H' := mul_le_mul_of_nonneg_left (step g) (show (0:ℝ)≤2 by norm_num)
    have J := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rb (mul_nonneg (pos g).le non)) bn.le
    linarith only [H',J]
  refine (Finset.sum_le_sum (fun g _ => quad g)).trans ?_
  rw [←Finset.sum_mul]
  change A*b≤ε
  dsimp [b]; rw [mul_div_assoc',(div_le_iff₀ (by linarith only [nn] : 0<A+1))]
  linarith only [hp]

#print axioms window_of_one_point
end KiwiLean.R404.Triangular.GPSPlane
