import KiwiLean.P5e.TubeEmbedding

/-! Mirror the deterministic steering geometry, not the law.
Both tubes use the same compact-start support estimate in the original coordinates. -/
namespace KiwiLean.P5e.Tube
open Metric Set KiwiLean.P5d Pieces MeasureTheory Restart Bonus
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 800000

def mirror (x : Path) : Path where
  toFun t i := x t i.rev
  continuous_toFun := continuous_pi fun i => (continuous_apply i.rev).comp x.continuous

theorem entrance_mirror (x : Path) : entrance (mirror x) = entrance x := by
  unfold entrance hit
  refine iInf_congr fun t => ?_
  have he : mirror x t ∈ Q ↔ x t ∈ Q := by
    constructor
    · intro h i
      fin_cases i
      · exact h 1
      · exact h 0
    · intro h i
      exact h i.rev
  rw [he]

theorem mirror_follow {x : Path} {s r : ℝ≥0} {R e : ℝ} {u v : Plane}
    (h : normWindow r (shift x s) ∈ follows (elbow (scaledPosition x s R)
      u.swap v.swap) e) :
    normWindow r (shift (mirror x) s) ∈ follows
      (elbow (scaledPosition (mirror x) s R) u v) e := by
  intro t
  have hh := h t
  rw [Prod.norm_def] at hh ⊢
  rw [max_comm]
  exact hh

def verticalEntry (a R D e : ℝ) (r : ℝ≥0) :=
  steering (arrivalStop a R) (arrival a R) r R (-D,-D) (-D,D) e

def verticalExit (a R D e L : ℝ) (r : ℝ≥0) :=
  steering (delay (arrivalStop a R) r) (verticalEntry a R D e r) r R
    (-D,L+2) (D,L+2) (1/2)

theorem vertical_entry_geometry {x : Path} {a R D e : ℝ} {r : ℝ≥0}
    (hR : 0 < R) (hr : Real.sqrt (r:ℝ) = R) (haD : a ≤ D) (hea : e < a)
    (he : e ≤ 1/2) (hD : 2 ≤ D) (hx : x ∈ verticalEntry a R D e r) :
    let s := (delay (arrivalStop a R) r x).toNNReal
    (s:ℝ≥0∞) < entrance (mirror x) ∧ ‖scaledPosition x s R‖ ≤ 5*D/4 ∧
      (scaledPosition (mirror x) s R).2 ≤ -1 := by
  have hn := ((arrival_decided a R).2 x hx.1).1
  let u := (arrivalStop a R x).toNNReal
  have hu : (u:ℝ≥0∞) < entrance (mirror x) := by
    rw [entrance_mirror,show (u:ℝ≥0∞) = _ from ENNReal.coe_toNNReal hn]
    exact hx.1
  have hz : min (scaledPosition (mirror x) u R).1
      (scaledPosition (mirror x) u R).2 ≤ -a := by
    rw [min_comm]
    exact (arrival_compact hR hx.1).2
  have hw : normWindow r (shift (mirror x) u) ∈
      follows (enter (scaledPosition (mirror x) u R) D) e :=
    mirror_follow (x := x) (s := u) (R := R)
      (u := (-D,-D)) (v := (D,-D)) hx.2
  obtain ⟨hs,hx₀,hx₁⟩ := enter_on_shift hu hR hr haD hea hz hw
  have he' : e*R ≤ D*R/4 := by
    linarith only [mul_le_mul_of_nonneg_right (show e ≤ D/4 by linarith) hR.le]
  have hp := position_rectangle hR (show 4/3 ≤ D by linarith)
    (hx₀.trans he') (hx₁.trans he')
  dsimp only
  rw [delay,ENNReal.toNNReal_add hn ENNReal.coe_ne_top,ENNReal.toNNReal_coe]
  refine ⟨hs,?_,hp.2⟩
  have hh := hp.1
  rw [Prod.norm_def] at hh ⊢
  rw [max_comm]
  exact hh

theorem vertical_pathwise {a R D e L : ℝ} {r : ℝ≥0}
    (hR : 0 < R) (hr : Real.sqrt (r:ℝ) = R) (haD : a ≤ D) (hea : e < a)
    (he : e ≤ 1/2) (hD : 2 ≤ D) (hL : 0 ≤ L) :
    verticalExit a R D e L r ⊆ parts entrance 0 ⁻¹' vertical (L*R) := by
  intro x hx
  let s := (delay (arrivalStop a R) r x).toNNReal
  obtain ⟨hs,_,hz⟩ := vertical_entry_geometry hR hr haD hea he hD hx.1
  have hw : normWindow r (shift (mirror x) s) ∈
      follows (horizontal (scaledPosition (mirror x) s R) L D) (1/2) :=
    mirror_follow (x := x) (s := s) (R := R)
      (u := (L+2,-D)) (v := (L+2,D)) hx.2
  have ho := (horizontal_on_shift hs hR hr hL (by linarith : 1 ≤ D) hz hw).2
  rw [entrance_mirror] at ho
  change L*R ≤ x (min (entrance x).toNNReal (entrance x).toNNReal) 1
  rw [min_self]
  exact ho.trans (sub_le_self _ zero_le_one)

/-- The early vertical displacement has only the compact arrival cost.
Unlike the horizontal piece, it requires no insertion or chain event. -/
theorem vertical_probability (a D e L : ℝ)
    (he₀ : 0 < e) (he₁ : e ≤ 1/2) (hea : e < a) (haD : a ≤ D)
    (hD : 2 ≤ D) (hL : 0 ≤ L) :
    ∃ c > (0:ℝ), ∀ (R : ℝ) (r : ℝ≥0),
      1 ≤ R → Real.sqrt (r:ℝ) = R → 0 < r →
      c * (Law (wiener unitCov)).real (arrival a R) ≤
        (Law (wiener unitCov)).real (parts entrance 0 ⁻¹' vertical (L*R)) := by
  obtain ⟨c,hc,hc'⟩ := elbowTube_support (-D,-D) (-D,D) e 4 he₀ (by norm_num)
  obtain ⟨d,hd,hd'⟩ := elbowTube_support (-D,L+2) (D,L+2) (1/2) (5*D/4)
    (by norm_num) (by linarith)
  refine ⟨d*c,by positivity,?_⟩
  intro R r hR hr hp
  let P := Law (wiener unitCov)
  let A := verticalEntry a R D e r
  let τ := delay (arrivalStop a R) r
  have hR' : 0 < R := by linarith
  have ht := hit_stop (Wedge.near_closed a R)
  have hcA : c * P.real (arrival a R) ≤ P.real A :=
    steer_probability (wiener_spec _) ht (arrival_decided a R) hp (position_legal ht R)
      (elbowTube_meas _ _ _) hc.le (fun x hx => hc' _ (arrival_compact hR' hx).1)
  have ha : Decided τ A :=
    (arrival_decided a R).steer_window ht (position_legal ht R) (elbowTube_meas _ _ _)
  have hdA : d * P.real A ≤ P.real (verticalExit a R D e L r) :=
    steer_probability (wiener_spec _) (ht.delay r) ha hp (position_legal (ht.delay r) R)
      (elbowTube_meas _ _ _) hd.le (fun x hx =>
        hd' _ (vertical_entry_geometry hR' hr haD hea he₁ hD hx).2.1)
  rw [mul_assoc]
  exact ((mul_le_mul_of_nonneg_left hcA hd.le).trans hdA).trans
    (measureReal_mono (vertical_pathwise hR' hr haD hea he₁ hD hL) (measure_ne_top P _))

#print axioms vertical_pathwise
#print axioms vertical_probability

end
end KiwiLean.P5e.Tube
