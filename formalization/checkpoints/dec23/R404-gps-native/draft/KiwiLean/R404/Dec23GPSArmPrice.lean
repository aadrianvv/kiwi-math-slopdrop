import KiwiLean.R404.Dec23GPSLocalTileCount
import KiwiLean.R404.Dec23GPSWindowMetric

/-! Scale-correct transfer: the exponent 5/4 in an *omitted*
four-flank probability exactly cancels the 2-D site count and the
R^(-3/4) first-activation clock. The resulting bound is uniform on the
entire signed time window, as required by the cutoff construction. -/
noncomputable section
open Real Set Filter Metric MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSQuad GPSCutoff GPSLocal

private theorem q_T (r T : ℝ) (hr : 0≤r) (ht : 0≤T) :
    (activatedBias r T hr ht).val≤T*r := by
  change 1-Real.exp (-(r*T))≤T*r
  linarith only [Real.add_one_le_exp (-(r*T))]

theorem quad_price (Q : Quad Plane) : ∃ K : ℝ,0<K ∧
    ∀ {R T rate b : ℝ} (rp : 0<R) (_r1 : 1≤R) (hr : 0≤rate) (hT : 0≤T) (t : ℕ) (keep : Config→Set Site),
    let q := activatedBias rate T hr hT
    0≤b → (∀i∈around rp Q, R^(5/4:ℝ)*((siteLaw half).prod (siteLaw q)).real (coreRisk i t keep)≤b) →
      q.val*(∑i : around rp Q,((siteLaw half).prod (siteLaw q)).real (coreRisk i t keep))≤K*T*(rate*R^(3/4:ℝ))*b := by
  obtain ⟨K,pos,ck⟩ := quad_mesh_count Q
  refine ⟨K,pos,?_⟩
  intro R T rate b rp r1 hr hT t keep q non h
  have P := Real.rpow_pos_of_pos rp (5/4:ℝ)
  have bd (i : around rp Q) :
      ((siteLaw half).prod (siteLaw q)).real (coreRisk i.val t keep)≤b/R^(5/4:ℝ) :=
    (le_div_iff₀ P).mpr (by simpa only [mul_comm] using h i i.prop)
  have sum_bd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bd i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at sum_bd
  have S := sum_bd.trans (mul_le_mul_of_nonneg_right (ck rp r1) (div_nonneg non P.le))
  have E : R^(3/4:ℝ)*R^(5/4:ℝ) = R^2 := by rw [←Real.rpow_add rp];norm_num
  have lower := mul_le_mul (q_T rate T hr hT) S (Finset.sum_nonneg (fun _ _ => measureReal_nonneg)) (mul_nonneg hT hr)
  apply lower.trans_eq
  rw [← E]; field_simp <;> ring

/-- Only localized arm costs at finitely many strictly macroscopic radii
are needed to get arbitrarily small *actual trajectory* error. One mesh-
independent cutoff has to control every selected radius simultaneously. -/
theorem signed_window_small_of_arm_control (d : Set (Quad Plane)) (hd : Dense d) {δ : ℝ} (dp : 0<δ)
    {T M : ℝ} (non : 0≤T) (M0 : 0≤M)
    {rate : ℝ→ℝ} (rate0 : ∀R,0≤rate R)
    (rate_bound : ∀ᶠ R in atTop, rate R*R^(3/4:ℝ)≤M)
    {α : Type*} (cut : α→ℝ→Config→Set Site) (meas : ∀a R i, MeasurableSet {w | i∈cut a R w})
    (small : ∀(G : Finset (GPSHereditary.Guard GPSQuad.Robust d)) (r : GPSHereditary.Guard GPSQuad.Robust d→ℝ),
      (∀g,0<r g) → ∀b>0, ∃a:α,∀ᶠ R in atTop, ∀(rp : 0<R) (g : G) (i : around rp g.val.val.2),
        R^(5/4:ℝ)*((siteLaw half).prod (siteLaw (activatedBias (rate R) T (rate0 R) non))).real
          (coreRisk i.val (macroRadius (r g.val) R) (cut a R))≤b) :
    ∀ε>0,∃a:α,∀ᶠ R in atTop,∀rp:0<R,
      markLaw.real {m|∃s∈Icc (-T) T, δ≤dist (encode R rp (process (rate R) (rate0 R) m s))
        (encode R rp (signedCut (rate R) (rate0 R) (cut a R) m s))}≤ε := by
  obtain ⟨G,r,rad,bound⟩ := signed_window_metric_bound d hd dp
  choose K pos Kb using (fun g : G => quad_price g.val.val.2)
  let A := ∑g : G,2*K g*T*M
  have nn : 0≤A := Finset.sum_nonneg (fun g _ => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pos g).le) non) M0)
  intro ε hp
  let b := ε/(A+1)
  have bn : 0<b := div_pos hp (by linarith only [nn])
  obtain ⟨a,hs⟩:=small G r rad b bn
  refine ⟨a,?_⟩
  filter_upwards [bound,hs,rate_bound,eventually_ge_atTop (1:ℝ)] with R HB H site r1 rp
  refine (HB rp (rate0 R) non (cut a R) (meas a R)).trans ?_
  have step (g : G) := Kb g rp r1 (rate0 R) non (macroRadius (r g.val) R) (cut a R) bn.le
    (fun i hi => H rp g ⟨i,hi⟩)
  have quad (g : G) : 2*(activatedBias (rate R) T (rate0 R) non).val*
      (∑i : around rp g.val.val.2, ((siteLaw half).prod (siteLaw (activatedBias (rate R) T (rate0 R) non))).real
        (coreRisk i (macroRadius (r g.val) R) (cut a R))) ≤ (2*K g*T*M)*b := by
    have H' := mul_le_mul_of_nonneg_left (step g) (show (0:ℝ)≤2 by norm_num)
    have J := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left site (mul_nonneg (pos g).le non)) bn.le
    linarith only [H',J]
  refine (Finset.sum_le_sum (fun g _ => quad g)).trans ?_
  rw [←Finset.sum_mul]
  change A*b≤ε
  dsimp [b]; rw [mul_div_assoc',(div_le_iff₀ (by linarith only [nn] : 0<A+1))]
  linarith only [hp]
#print axioms quad_price
#print axioms signed_window_small_of_arm_control
end KiwiLean.R404.Triangular.GPSPlane
