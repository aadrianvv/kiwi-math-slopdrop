import KiwiLean.P5e.TubeStep
import Mathlib.Basic.ENNReal.BigOperators

/-! Choose a square grid finely enough that the exponentially small
failure probability is dominated by the polynomial endpoint gain. -/
namespace KiwiLean.P5e.Tube
open MeasureTheory ProbabilityTheory Real KiwiLean.P5d Pieces Finset
noncomputable section

def mass (L e : ℝ) (m : ℕ) :=
  (floorPDF L*(e/m))^2 - 4*(exp 1 * exp (-(e*m)))

theorem good_mesh {L e : ℝ} (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ L ≤ e*m ∧ e/m ≤ 1 ∧ 0 < mass L e m := by
  let a := floorPDF L
  have ha : 0 < a := floor_pos L
  obtain ⟨m,hm⟩ := exists_nat_gt
    (max (max (L/e) e) (24*exp 1/(a^2*e^5)))
  obtain ⟨hl,hu⟩ := max_lt_iff.mp hm
  obtain ⟨hv,hw⟩ := max_lt_iff.mp hl
  have hp := he.trans hw
  refine ⟨m,by exact_mod_cast hp,?_,(div_le_one hp).mpr hw.le,?_⟩
  · rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hv).le
  have hh := (div_lt_iff₀ (by positivity : 0 < a^2*e^5)).mp hu
  have hx := pow_div_factorial_le_exp (e*m) (by positivity) 3
  norm_num [Nat.factorial] at hx
  unfold mass
  rw [sub_pos,exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  change 4*exp 1 < (a*(e/m))^2 * exp (e*m)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  field_simp
  linarith only [hh]

def route {N : ℕ} (hn : 0 < N) (x : Fin N → Plane) (r K : ℝ) :=
  {w : WalkPath 2 | ∀ i, segment hn i w ∈ steer (x i) r K}

theorem route_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure (WalkPath 2)}
    (H : BrownianMesh X μ B) (h : (B : Measure (WalkPath 2)).map (endpoint axes) = planar 1)
    {L e : ℝ} {m : ℕ} (he : 0 < e) (hm : 0 < m) (hu : e/m ≤ 1) (hp : 0 < mass L e m)
    (hn : 0 < m^2) (x : Fin (m^2) → Plane) (hx : ∀ i, ‖x i‖ ≤ L) :
    mass L e m ^ (m^2) ≤ (B : Measure (WalkPath 2)).real (route hn x (e/m) (e*m)) := by
  let ν := (B : Measure (WalkPath 2))
  let S := fun i ↦ steer (x i) (e/m) (e*m)
  have heq : ν (route hn x (e/m) (e*m)) = ∏ i, ν (S i) := by
    have hi : iIndepFun (fun i ↦ segment (d := 2) hn i) ν := by
      refine (iIndepFun_iff_map_fun_eq_pi_map
        (fun i ↦ (segment_measurable hn i).aemeasurable)).mpr ?_
      unfold ν
      simp_rw [H.segment_map hn]
      simpa only [Measure.map_id] using (H.segment_law hn).map_eq
    have hr : route hn x (e/m) (e*m) = ⋂ i ∈ (univ : Finset (Fin (m^2))),
        segment hn i ⁻¹' S i := by
      ext w
      simp [route,S]
    rw [hr,hi.measure_inter_preimage_eq_mul univ (sets := S) (fun i _ ↦ steer_meas _ _ _)]
    refine prod_congr rfl fun i _ ↦ ?_
    have he := H.segment_map hn i
    exact (Measure.map_apply (segment_measurable hn i) (show MeasurableSet (S i) from
      steer_meas _ _ _)).symm.trans (congrArg (fun p : Measure (WalkPath 2) ↦ p (S i)) he)
  rw [measureReal_def,heq,ENNReal.toReal_prod]
  have hb (i : Fin (m^2)) : mass L e m ≤ ν.real (S i) :=
    steer_bound H h (hx i) (div_pos he (by positivity)) hu _
  simpa only [prod_const,card_univ,Fintype.card_fin,measureReal_def] using
    prod_le_prod₀ (s := univ) (fun _ _ ↦ hp.le) (fun i _ ↦ hb i)

#print axioms route_bound
end
end KiwiLean.P5e.Tube