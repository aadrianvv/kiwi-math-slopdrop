import KiwiLean.P5a.DualDrift

/-! Prefix measurability and finite-fuel integrability for the
two-clock process. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {Ξ : Type*} [MeasurableSpace Ξ] {R M : ℝ} {N : ℕ}

theorem measurable_live {a : Ξ → Proposal} (ha : Measurable a) :
    MeasurableSet {ω | live (a ω)} :=
  (measurableSet_lt measurable_const ha.fst).inter (measurableSet_lt measurable_const ha.snd)

theorem measurable_active {s : Ξ → State} (hs : Measurable s) :
    MeasurableSet {ω | active (s ω)} :=
  (measurable_live hs.snd.fst).union (measurableSet_lt measurable_const hs.snd.snd)

theorem measurable_charge {a : Ξ → Proposal} (ha : Measurable a) :
    Measurable (fun ω ↦ charge M (a ω)) :=
  Measurable.ite (measurableSet_le (ha.fst.add ha.snd) measurable_const)
    (ha.fst.mul ha.snd) measurable_const

theorem measurable_potential (R M : ℝ) : Measurable (potential R M) := by
  have hs : Measurable (id : State → State) := measurable_id
  exact ((measurable_charge hs.fst).sub (hs.snd.fst.fst.mul hs.snd.fst.snd)).sub
    (((measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp hs.snd.snd).mul measurable_const)

theorem measurable_evolve {s : Ξ → State} {p : Ξ → Proposal} {t : Ξ → ℝ}
    (hs : Measurable s) (hp : Measurable p) (ht : Measurable t) :
    Measurable (fun ω ↦ evolve R (s ω) (p ω) (t ω)) := by
  have ha : Measurable (fun ω ↦ obs (s ω) (p ω)) :=
    Measurable.ite (measurable_live hs.fst) hs.fst hp
  have hb : Measurable (fun ω ↦ sk R (s ω)) :=
    Measurable.ite (measurable_live hs.snd.fst) hs.snd.fst measurable_const
  have hn : Measurable (fun ω ↦ left (s ω)) :=
    Measurable.ite (measurable_live hs.snd.fst) hs.snd.snd
      ((measurable_of_countable (fun n : ℕ ↦ n-1)).comp hs.snd.snd)
  have hy : Measurable (fun ω ↦ roll (obs (s ω) (p ω)) (sk R (s ω)) (t ω)) :=
    jump_measurable (ha.fst.min hb.fst) (ha.snd.min hb.snd) ht
  exact Measurable.ite (measurable_active hs) (((ha.fst.add hy).prodMk
    (ha.snd.sub hy)).prodMk (((hb.fst.add hy).prodMk (hb.snd.sub hy)).prodMk hn)) hs

theorem path_meas (R : ℝ) (N n : ℕ) : Measurable (path R N n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_evolve ih (proposal_meas n) (toss_meas n)

theorem path_prefix (R : ℝ) (N n : ℕ) (u v : Tape)
    (h : ∀ i < n, u i = v i) : path R N n u = path R N n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [path,path,ih (fun i hi ↦ h i (by omega))]
    unfold proposal toss
    rw [h n (by omega)]

variable {π : Measure Proposal} [IsProbabilityMeasure π]

theorem live_slot (hp : ∀ᵐ p ∂π, live p) (n : ℕ) :
    ∀ᵐ ω ∂source π, live (proposal n ω) := by
  have h : ∀ᵐ p ∂(source π).map (proposal n), live p := by rwa [proposal_law]
  exact ae_of_ae_map (proposal_meas n).aemeasurable h

theorem path_bounded (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N n : ℕ) :
    ∀ᵐ ω ∂source π, bounded R N (path R N n ω) := by
  induction n with
  | zero => exact ae_of_all _ fun _ ↦ initial_bounded hr N
  | succ n ih =>
    filter_upwards [ih,live_slot hp n] with ω hs hω
    exact evolve_bounded hs hr hω (toss n ω)

theorem path_integrable (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N n : ℕ) (M : ℝ) :
    Integrable (fun ω ↦ potential R M (path R N n ω)) (source π) :=
  (integrable_const (M^2+R^2+N*(R^2+M^2))).mono'
    ((measurable_potential R M).comp (path_meas R N n)).aestronglyMeasurable
    ((path_bounded hp hr N n).mono fun _ hs ↦ potential_bound hs M)

#print axioms path_integrable
end
end KiwiLean.P5a.Crossing.Dual
