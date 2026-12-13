import KiwiLean.P5e.TubeDBase

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

def mass (d : ℕ) (L e : ℝ) (m : ℕ) :=
  (Tube.floorPDF L*(e/m))^d - capCost d*exp (-(1/24)*(e*m))

theorem good_mesh (d : ℕ) {L e : ℝ} (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ L ≤ e*m ∧ e/m ≤ 1 ∧ 2*(d:ℝ) ≤ (e*m/12)^2 ∧
      0 < mass d L e m := by
  have ht := ((Real.summable_pow_mul_exp_neg_nat_mul d
    (by positivity : 0 < e/24)).mul_left (capCost d)).tendsto_atTop_zero
  have ha := Tube.floor_pos L
  have hg := ht.eventually (gt_mem_nhds (show 0 < (Tube.floorPDF L*e)^d by positivity))
  obtain ⟨m,hm,hu⟩ := (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (max (max (L/e) e) (12*√(2*(d:ℝ))/e)))).and hg).exists
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hm
  obtain ⟨hv,hw⟩ := max_lt_iff.mp hl
  have hp := he.trans hw
  refine ⟨m,by exact_mod_cast hp,?_,(div_le_one hp).mpr hw.le,?_,?_⟩
  · rw [mul_comm]
    exact ((div_lt_iff₀ he).mp hv).le
  · have hh := (div_lt_iff₀ he).mp hr
    exact (Real.sqrt_le_iff.mp (show √(2*(d:ℝ)) ≤ e*m/12 by linarith)).2
  · rw [mass,sub_pos,← mul_div_assoc,div_pow,lt_div_iff₀ (by positivity)]
    rw [show -(1/24)*(e*(m:ℝ)) = -(e/24)*m by ring,mul_right_comm,mul_assoc]
    exact hu

def route {N : ℕ} (hn : 0 < N) (x : Fin N → VectorD d) (r K : ℝ) :=
  {w : Piece d | ∀ i, segment hn i w ∈ steer (x i) r K}

theorem route_bound {L e : ℝ} {m : ℕ} (he : 0 < e) (hm : 0 < m)
    (hu : e/m ≤ 1) (hc : 2*(d:ℝ) ≤ (e*m/12)^2) (hp : 0 < mass d L e m)
    (hn : 0 < m^2) (x : Fin (m^2) → VectorD d) (hx : ∀ i, ‖x i‖ ≤ L) :
    mass d L e m ^ (m^2) ≤ (standard d : Measure (Piece d)).real (route hn x (e/m) (e*m)) := by
  have H := wiener_spec (High.identityMatrix d)
  let ν := (standard d : Measure (Piece d))
  let S := fun i ↦ steer (x i) (e/m) (e*m)
  have heq : ν (route hn x (e/m) (e*m)) = ∏ i, ν (S i) := by
    have hi : iIndepFun (fun i ↦ segment (d := d) hn i) ν := by
      refine (iIndepFun_iff_map_fun_eq_pi_map
        (fun i ↦ (segment_measurable hn i).aemeasurable)).mpr ?_
      change (wiener (High.identityMatrix d) : Measure (Piece d)).map (fun w i => segment hn i w) =
        Measure.pi (fun i => (wiener (High.identityMatrix d) : Measure (Piece d)).map (segment hn i))
      simp_rw [H.segment_map hn]
      simpa only [Measure.map_id] using (H.segment_law hn).map_eq
    have hr : route hn x (e/m) (e*m) = ⋂ i ∈ (Finset.univ : Finset (Fin (m^2))),
        segment hn i ⁻¹' S i := by
      ext w
      simp [route,S]
    rw [hr,hi.measure_inter_preimage_eq_mul Finset.univ (sets := S) (fun i _ ↦ steer_meas _ _ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have he := H.segment_map hn i
    exact (Measure.map_apply (segment_measurable hn i) (show MeasurableSet (S i) from
      steer_meas _ _ _)).symm.trans (congrArg (fun p : Measure (Piece d) ↦ p (S i)) he)
  rw [measureReal_def,heq,ENNReal.toReal_prod]
  have hb (i : Fin (m^2)) : mass d L e m ≤ ν.real (S i) :=
    steer_bound (hx i) (div_pos he (by positivity)) hu (by positivity) hc
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,measureReal_def] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hp.le) (fun i _ ↦ hb i)

#print axioms route_bound

end
end KiwiLean.P5e.TubeD
