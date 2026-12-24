import KiwiLean.P5a.LaunchPrice

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

theorem early_later (hE : Early i E) (h : i ≤ j) : Early j E :=
  ⟨hE.1,fun x y hxy => hE.2 x y (fun _ hn => hxy _ (hn.trans_le h))⟩

theorem early_inter {F : Set Tape} (hE : Early i E) (hF : Early i F) : Early i (E ∩ F) :=
  ⟨hE.1.inter hF.1,fun x y h => and_congr (hE.2 x y h) (hF.2 x y h)⟩

/-- A tested one-event tower rule; the entire conditioning event is
fixed before the proposal and uniform of slot i are revealed. -/
theorem event_step (π : Measure Proposal) [IsProbabilityMeasure π] (R : ℝ) (N : ℕ)
    (hE : Early i E) {g : State → ℝ} (hg : Measurable g) (hb : ∀ s, ‖g s‖ ≤ 1) :
    (∫ ω, E.indicator (fun x => g (path R N (i+1) x)) ω ∂source π) =
    ∫ ω, E.indicator (fun x => ∫ p, ∫ t, g (evolve R (path R N i x) p t)
      ∂unitLaw ∂π) ω ∂source π := by
  classical
  let Y (ω : Tape) : Bool × State := (if ω ∈ E then true else false, path R N i ω)
  let G (z : (Bool × State) × Proposal × ℝ) :=
    if z.1.1 then g (evolve R z.1.2 z.2.1 z.2.2) else 0
  have hy : Measurable Y :=
    (Measurable.ite hE.1 measurable_const measurable_const).prodMk (path_meas R N i)
  have he (x y : Tape) (h : ∀ n < i, x n = y n) : Y x = Y y := by
    simp only [Y,hE.2 x y h,path_prefix R N i x y h]
  have hm : Measurable G :=
    Measurable.ite (measurableSet_eq_fun measurable_fst.fst measurable_const)
      (hg.comp (measurable_evolve measurable_fst.snd measurable_snd.fst measurable_snd.snd))
      measurable_const
  have hG (x) : ‖G x‖ ≤ 1 := by unfold G; split; exact hb _; simp
  have hleft (ω : Tape) : E.indicator (fun x => g (path R N (i+1) x)) ω = G (Y ω,ω i) := by
    by_cases hw : ω ∈ E <;> simp [Y,G,hw,path,proposal,toss]
  simp_rw [hleft]
  rw [slot_average i hy he hm hG]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hw : ω ∈ E <;> simp [Y,G,hw]

/-- Exact, finite conditional killed transition on the actual event
tape. This holds for every prefix event already at or beyond the launch. -/
theorem tower (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hE : Early j E)
    (hc : ∀ ω ∈ E, (path R N j ω).2.2 ≤ k) (m : ℕ) (hf : Test f) :
    (∫ ω, E.indicator (fun x => price R k f (path R N (j+m) x)) ω ∂source π) =
    ∫ ω, E.indicator (fun x => price R k (land π R m f) (path R N j x)) ω ∂source π := by
  induction m generalizing f with
  | zero =>
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases he : ω ∈ E
    · rw [indicator_of_mem he,indicator_of_mem he,Nat.add_zero,price,price]
      split
      next h =>
        have hz := (flight_edges (path_width _ _ _ _) h).2
        rw [land,ite_eq_left hz]
      next => rfl
    · simp [he]
  | succ m ih =>
    have hE' := early_later hE (Nat.le_add_right j m)
    rw [← Nat.add_assoc,event_step π R N hE' (price_meas R k hf.1) (price_bound R k hf)]
    have hi := ih (land_test hp hf R 1)
    rw [← land_add,add_comm 1 m] at hi
    refine Eq.trans ?_ hi
    apply integral_congr_ae
    filter_upwards [path_bounded hp hr N (j+m)] with ω hw
    by_cases he : ω ∈ E
    · rw [indicator_of_mem he,indicator_of_mem he]
      have h := (counter_mono (R := R) (N := N) (ω := ω)
        (Nat.le_add_right j m)).trans (hc ω he)
      exact price_step hp hw.1 (path_width _ _ _ _) h hf
    · simp [he]

/-- Offset at the given event and the requested crossing index,
strictly before its exit. -/
def hit (R : ℝ) (N k : ℕ) (J : Set ℝ) (i : ℕ) : Set Tape :=
  {ω | flight k (path R N i ω) ∧ offset R (path R N i ω) ∈ J}

theorem early_hit (R : ℝ) (N k : ℕ) {J : Set ℝ} (hJ : MeasurableSet J) (i : ℕ) :
    Early i (hit R N k J i) := by
  refine ⟨(flight_meas (path_meas R N i) k).inter
    (hJ.preimage ((offset_meas R).comp (path_meas R N i))),?_⟩
  intro x y he
  simp only [hit,mem_ofPred_eq,path_prefix R N i x y he]

theorem test_bin {J : Set ℝ} (hJ : MeasurableSet J) : Test (J.indicator 1) := by
  refine ⟨measurable_const.indicator hJ,fun x => ?_⟩
  by_cases hx : x ∈ J <;> simp [hx]

theorem hit_tower (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hE : Early j E)
    (hc : ∀ ω ∈ E, (path R N j ω).2.2 ≤ k) (m : ℕ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (source π).real (E ∩ hit R N k J (j+m)) =
    ∫ ω, E.indicator (fun x => price R k (land π R m (J.indicator 1))
      (path R N j x)) ω ∂source π := by
  rw [← tower hp hr hE hc m (test_bin hJ),← integral_indicator_one
    (hE.1.inter (early_hit R N k hJ (j+m)).1)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hw : ω ∈ E
  · by_cases hf : flight k (path R N (j+m) ω)
    · by_cases hz : offset R (path R N (j+m) ω) ∈ J <;>
        simp [Set.indicator,hit,hw,hf,hz,price]
    · simp [Set.indicator,hit,hw,hf,price]
  · simp [hw]

end
end KiwiLean.P5a.Crossing.Dual.Launch