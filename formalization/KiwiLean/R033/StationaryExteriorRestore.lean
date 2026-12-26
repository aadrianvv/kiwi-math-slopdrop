import KiwiLean.R033.StationaryExteriorPrice

/-! Restore the missing upper noise in the presence of a fixed
stationary barrier. The lower edge contributes a varying factor to
that barrier which converges locally uniformly to one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def restoredWall (G : PathLaw stationary) (g : C(ℝ,ℝ)) (w : G.Ω) (a : ℝ) : C(ℝ,ℝ) :=
  ⟨fun t => edge t a * g t + exteriorPerturbation G w t,
    ((show Continuous (fun t => edge t a) by unfold edge; fun_prop).mul g.continuous).add
      (exteriorPerturbation_cont ..)⟩

theorem restoredWall_cont (G : PathLaw stationary) (g : C(ℝ,ℝ)) (w : G.Ω) :
    Continuous (restoredWall G g w) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun u : ℝ × ℝ =>
    edge u.2 u.1 * g u.2 + exteriorPerturbation G w u.2)
  exact ((show Continuous (fun u : ℝ × ℝ => edge u.2 u.1) by unfold edge; fun_prop).mul
    (g.continuous.comp continuous_snd)).add ((exteriorPerturbation_cont ..).comp continuous_snd)

theorem restoredWall_band (G : PathLaw stationary) {g : C(ℝ,ℝ)} {D a b : ℝ}
    (band : ∀ t, t ≤ 0 → |g t| ≤ exteriorCap D t) (ap : 0 ≤ a) (bp : 0 ≤ b)
    {w : G.Ω} (hw : w ∈ exteriorEnvelope G b) (t : ℝ) (ht : t ≤ 0) :
    |restoredWall G g w a t| ≤ exteriorCap (D+b) t := by
  have le : edge t a ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) ap)
  rw [exteriorCap,add_mul]
  apply (abs_add_le ..).trans
  refine add_le_add ?_ (exteriorPerturbation_band G bp hw t ht)
  rw [abs_mul,abs_of_pos (edge_pos ..)]
  exact (mul_le_of_le_one_left (abs_nonneg _) le).trans (band t ht)

theorem stationary_exterior_restore (F : FBM.{0} (1/2)) (G : PathLaw stationary) {l : ℝ} {K : ℕ}
    (wide : l ≤ reverseClock 0 1) (cover : reverseClock 0 K ≤ l) (g : C(ℝ,ℝ)) :
    let f := fun w => exteriorPrice F l K (restoredWall G g w (exp l))
    Measurable f ∧ (∫ w, f w ∂G.μ) = stationaryExteriorPrice G l g := by
  intro f
  obtain ⟨Q,rep⟩ := exterior_price_rep F wide cover
  let L := completedSech G Q
  let h := fun t => edge t (exp l)*g t
  let E := terminalTest l 0 h
  let A := L.path ⁻¹' E
  have ma : MeasurableSet A := L.path_meas (terminalTest_meas ..)
  have read : f = fun w => Q.μ.real ((fun x => (x,w)) ⁻¹' A) := by
    funext w
    unfold f
    rw [rep _ (restoredWall G g w _).continuous]
    apply congrArg Q.μ.real
    ext x
    apply forall_congr' fun t => forall_congr' fun ht => ?_
    change Q.X t x ≤ h t + -(edge t (exp 0) * G.X t w) ↔
      Q.X t x + edge t (exp 0) * G.X t w ≤ h t
    rw [←sub_eq_add_neg,le_sub_iff_add_le]
  rw [read]
  have m := measurable_measure_prodMk_right (μ:=Q.μ) ma
  refine ⟨m.ennreal_toReal,?_⟩
  simp only [measureReal_def]
  rw [integral_toReal m.aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _),
    ← Measure.prod_apply_symm ma]
  change L.μ.real (below L.X (Icc l 0) h) = _
  rw [L.below_price_unique (upperEdgeLaw G (exp l))]
  change G.μ.real _ = _
  apply congrArg G.μ.real
  ext w
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  change edge t (exp l) * G.X t w ≤ edge t (exp l)*g t ↔ G.X t w ≤ g t
  exact mul_le_mul_iff_right₀ (edge_pos ..)

#print axioms stationary_exterior_restore
end KiwiLean.R033
