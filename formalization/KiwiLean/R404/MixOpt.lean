import KiwiLean.R404.MixFiber

/-! # Annular likelihood tests and one-sided comparison -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}
variable {d : ℝ}

def opt (s r m t : ℕ) (d : ℝ) :=
  {w : Config | let x := readColors (GPSLocal.band 0 r m) w
                score s t x ≤ (1-d)*score 0 t x}

theorem opt_reads (s r m t : ℕ) (d : ℝ) :
    ReadsColors (GPSLocal.band 0 r m) (opt s r m t d) := by
  intro w v eq
  have he : readColors (GPSLocal.band 0 r m) w = readColors _ v :=
    funext fun i => eq i.property
  simp only [opt,mem_ofPred,he]

theorem opt_remote (s r m t : ℕ) (d : ℝ) : Remote r (opt s r m t d) :=
  ⟨_,finite_band ..,opt_reads ..,fun _ hx => lt_of_not_ge hx.2⟩

theorem opt_mono (s r m t : ℕ) (dp : 0 ≤ d) : opt s r m t d ⊆ opt s r m t 0 := by
  intro w h
  let x := readColors (GPSLocal.band 0 r m) w
  have pos : 0 ≤ score 0 t x := div_nonneg (mass_nn _) (ch_nn ..)
  exact (show score s t x ≤ (1-d)*score 0 t x from h).trans
    (mul_le_mul_of_nonneg_right (by linarith : 1-d ≤ 1-0) pos)

theorem opt_yes (e : Remote r E) (incl : E ⊆ opt s r m t d) :
    broad s r m t E ≤ (1-d)*broad 0 r m t E := by
  let : Fintype (GPSLocal.band 0 r m) := (finite_band ..).fintype
  rw [sum_broad _ _ e,sum_broad _ _ e,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  rcases (fiber x ∩ (frozen 0 r t ∩ E)).eq_empty_or_nonempty with nil|⟨w,hw,_,hit⟩
  · rw [nil,mass,measureReal_empty,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ (mass_nn _)
  rw [← (show readColors (GPSLocal.band 0 r m) w = x from hw)]
  exact incl hit

theorem opt_no (e : Remote r E) (incl : E ⊆ (opt s r m t d)ᶜ) :
    (1-d)*broad 0 r m t E ≤ broad s r m t E := by
  let : Fintype (GPSLocal.band 0 r m) := (finite_band ..).fintype
  rw [sum_broad _ _ e,sum_broad _ _ e,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  rcases (fiber x ∩ (frozen 0 r t ∩ E)).eq_empty_or_nonempty with nil|⟨w,hw,_,hit⟩
  · rw [nil,mass,measureReal_empty,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ (mass_nn _)
  rw [← (show readColors (GPSLocal.band 0 r m) w = x from hw)]
  exact le_of_not_ge (incl hit)

theorem broad_nn (s r m t : ℕ) (E : Set Config) : 0 ≤ broad s r m t E :=
  div_nonneg (mass_nn _) (ch_nn ..)

theorem broad_mono (s r m t : ℕ) (incl : E ⊆ F) : broad s r m t E ≤ broad s r m t F :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter Subset.rfl incl)) (ch_nn ..)

theorem broad_split (s r m t : ℕ) (E : Set Config) (f : MeasurableSet F) :
    broad s r m t (E ∩ F) + broad s r m t (E ∩ Fᶜ) = broad s r m t E := by
  unfold broad mass
  rw [← add_div,← inter_assoc,← inter_assoc]
  exact congrArg (· / charge s t) (measureReal_inter_add_sdiff f)

#print axioms opt_yes
#print axioms opt_no
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
