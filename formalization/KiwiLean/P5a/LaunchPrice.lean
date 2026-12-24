import KiwiLean.P5a.DualLanding
import KiwiLean.P5a.DualVisit
import KiwiLean.P5a.DualConditional

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

/-- A strictly interior visit during crossing k. All crossings are
numbered by the count of future launches, hence in descending order. -/
def flight (k : ℕ) (s : State) := s.2.2 = k ∧ live s.2.1

open Classical in
def price (R : ℝ) (k : ℕ) (f : ℝ → ℝ) (s : State) :=
  if flight k s then f (offset R s) else 0

theorem flight_meas {α : Type*} [MeasurableSpace α] {S : α → State} (h : Measurable S)
    (k : ℕ) : MeasurableSet {x | flight k (S x)} :=
  (measurableSet_eq_fun h.snd.snd measurable_const).inter (measurable_live h.snd.fst)

theorem offset_meas (R : ℝ) : Measurable (offset R) := by
  have hs : Measurable (id : State → State) := measurable_id
  exact Measurable.ite (measurable_live hs.snd.fst)
    (hs.snd.fst.fst.sub measurable_const) measurable_const

theorem price_meas (R : ℝ) (k : ℕ) (hf : Measurable f) :
    Measurable (price R k f) := by
  classical
  exact Measurable.ite (flight_meas measurable_id k)
    (hf.comp (offset_meas R)) measurable_const

theorem price_bound (R : ℝ) (k : ℕ) (hf : Test f) (s : State) :
    ‖price R k f s‖ ≤ 1 := by
  unfold price
  split
  · rw [Real.norm_eq_abs,abs_of_nonneg (hf.2 _).1]
    exact (hf.2 _).2
  · simp

theorem path_width (R : ℝ) (N i : ℕ) (ω : Tape) : width R (path R N i ω) := by
  induction i with
  | zero => simp [width,path,initial,live]
  | succ i ih =>
    rw [path]
    by_cases h : active (path R N i ω)
    · exact fun _ => (width_next ih h _ _).2.1
    · rwa [evolve,ite_eq_right h]

theorem left_decreases (R : ℝ) (s : State) (p : Proposal) (t : ℝ) :
    (evolve R s p t).2.2 ≤ s.2.2 := by
  unfold evolve
  split
  · change left s ≤ _
    unfold left
    split <;> omega
  · exact le_rfl

theorem counter_mono {i j : ℕ} (h : i ≤ j) :
    (path R N j ω).2.2 ≤ (path R N i ω).2.2 := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [path]; exact (left_decreases _ _ _ _).trans ih

/-- After entering counter ≤ k, flight k cannot restart if it ends. -/
theorem flight_prev (hc : s.2.2 ≤ k) {t : ℝ} (h : flight k (evolve R s p t)) :
    flight k s := by
  have he := le_antisymm hc (h.1.symm.trans_le (left_decreases R s p t))
  refine ⟨he,?_⟩
  by_contra hd
  by_cases ha : active s
  · have hh := h.1
    rw [evolve,ite_eq_left ha] at hh
    change left s = k at hh
    rw [left,ite_eq_right hd] at hh
    have := ha.resolve_left hd
    omega
  · rw [evolve,ite_eq_right ha] at h
    exact hd h.2

theorem flight_edges (hw : width R s) (h : flight k s) :
    s.2.1 = edges R (offset R s) ∧ |offset R s| < R := by
  have he := hw h.2
  obtain ⟨h₁,h₂⟩ := h.2
  rw [offset,ite_eq_left h.2]
  exact ⟨Prod.ext (by simp only [edges]; ring) (by simp only [edges]; linarith),
    abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem after_price (π : Measure Proposal) (R : ℝ) (k : ℕ) (f : ℝ → ℝ)
    (a : Proposal) (z y : ℝ) :
    price R k f (after a (edges R z) k y) = land π R 0 f (z+y) := by
  have hl : live (move (edges R z) y) ↔ |z+y| < R := by
    simp only [live,move,edges,abs_lt]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases h : |z+y| < R
  · have he : R+z+y-R = z+y := by ring
    simp [price,flight,after,offset,hl,h,land]
    exact congrArg f he
  · simp [price,flight,after,hl,h,land]

theorem one_quote {a b : Proposal} (ha : live a) (hb : live b) (hf : Measurable f) :
    (∫ t, f (roll a b t) ∂unitLaw) = quote f (clipped a b) (clipped a b) := by
  let A : Gap := ⟨a.1,a.2,ha.1,ha.2⟩
  let B : Gap := ⟨b.1,b.2,hb.1,hb.2⟩
  change (∫ t, f (A.step B t) ∂unitLaw) = _
  rw [A.step_average B hf]
  rfl

/-- One step of the actual two-clock tape prices exactly the killed
kernel once the requested crossing has started (or already ended). -/
theorem price_step (hp : ∀ᵐ p ∂π, live p)
    (hs : valid s) (hw : width R s) (hc : s.2.2 ≤ k) (hf : Test f) :
    (∫ p, ∫ t, price R k f (evolve R s p t) ∂unitLaw ∂π) =
      price R k (land π R 1 f) s := by
  by_cases h : flight k s
  · have hdead : ¬ live s.1 := hs.2.2.resolve_right (not_not.mpr h.2)
    have ha : active s := Or.inl h.2
    obtain ⟨he,hi⟩ := flight_edges hw h
    conv_rhs => rw [price,ite_eq_left h,land,ite_eq_left hi]
    apply integral_congr_ae
    filter_upwards [hp] with p hl
    have ha' (t : ℝ) : evolve R s p t =
        after p (edges R (offset R s)) k (roll p (edges R (offset R s)) t) := by
      rw [evolve,ite_eq_left ha,obs,ite_eq_right hdead,sk,ite_eq_left h.2,
        left,ite_eq_left h.2,h.1,he]
    simp_rw [ha',after_price π]
    exact one_quote hl (edges_live hi) ((land_test hp hf R 0).shift (offset R s)).1
  · have hz (p : Proposal) (t : ℝ) : price R k f (evolve R s p t) = 0 := by
      rw [price,ite_eq_right (mt (flight_prev hc) h)]
    simp only [hz,integral_zero]
    rw [price,ite_eq_right h]

end
end KiwiLean.P5a.Crossing.Dual.Launch