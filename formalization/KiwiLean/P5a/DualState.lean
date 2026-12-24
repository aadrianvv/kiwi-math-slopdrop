import KiwiLean.P5a.EventSource

/-! Two clocks driven by one stream of independent proposal pairs and
uniforms. The counter stores *unlaunched* skeleton crossings. A step
spends one uniform even when only the skeleton is renewed. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

/-- Relative observation distances, relative skeleton distances,
number of unlaunched skeleton crossings. -/
abbrev State := Proposal × Proposal × ℕ
def initial (N : ℕ) : State := ((0,0),(0,0),N)
def live (p : Proposal) : Prop := 0 < p.1 ∧ 0 < p.2
def feasible (p : Proposal) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2
def active (s : State) : Prop := live s.2.1 ∨ 0 < s.2.2
def valid (s : State) : Prop :=
  feasible s.1 ∧ feasible s.2.1 ∧ (¬ live s.1 ∨ ¬ live s.2.1)

open Classical in
def obs (s : State) (p : Proposal) : Proposal := if live s.1 then s.1 else p
open Classical in
def sk (R : ℝ) (s : State) : Proposal := if live s.2.1 then s.2.1 else (R,R)
open Classical in
def left (s : State) : ℕ := if live s.2.1 then s.2.2 else s.2.2 - 1
def move (a : Proposal) (y : ℝ) : Proposal := (a.1+y,a.2-y)
def roll (a b : Proposal) (t : ℝ) : ℝ := jump (min a.1 b.1) (min a.2 b.2) t
def after (a b : Proposal) (k : ℕ) (y : ℝ) : State := (move a y,move b y,k)

open Classical in
def evolve (R : ℝ) (s : State) (p : Proposal) (t : ℝ) : State :=
  if active s then after (obs s p) (sk R s) (left s) (roll (obs s p) (sk R s) t)
  else s

def path (R : ℝ) (N : ℕ) : ℕ → Tape → State
  | 0, _ => initial N
  | n+1, ω => evolve R (path R N n ω) (proposal n ω) (toss n ω)

variable {s : State} {a b p : Proposal} {R M : ℝ}

theorem initial_valid (N : ℕ) : valid (initial N) := by
  simp [valid,initial,live,feasible]

theorem obs_live (s : State) (hp : live p) : live (obs s p) := by
  unfold obs
  split <;> assumption

theorem sk_live (s : State) (hr : 0 < R) : live (sk R s) := by
  unfold sk
  split
  · assumption
  · exact ⟨hr,hr⟩

theorem valid_after (ha : live a) (hb : live b) (k : ℕ) (t : ℝ) :
    valid (after a b k (roll a b t)) := by
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  unfold roll jump
  split
  · have hh := lt_min ha₁ hb₁
    have h₁ := min_le_left a.1 b.1
    have h₂ := min_le_right a.1 b.1
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · change 0 ≤ a.1 + -min a.1 b.1
      linarith
    · change 0 ≤ a.2 - -min a.1 b.1
      linarith
    · change 0 ≤ b.1 + -min a.1 b.1
      linarith
    · change 0 ≤ b.2 - -min a.1 b.1
      linarith
    rcases le_total a.1 b.1 with h | h
    · exact .inl fun hw ↦ (by
        have hx : 0 < a.1 + -min a.1 b.1 := hw.1
        rw [min_eq_left h,add_neg_cancel] at hx
        exact lt_irrefl _ hx)
    · exact .inr fun hw ↦ (by
        have hx : 0 < b.1 + -min a.1 b.1 := hw.1
        rw [min_eq_right h,add_neg_cancel] at hx
        exact lt_irrefl _ hx)
  · have hh := lt_min ha₂ hb₂
    refine ⟨⟨(add_pos ha₁ hh).le,sub_nonneg.mpr (min_le_left _ _)⟩,
      ⟨(add_pos hb₁ hh).le,sub_nonneg.mpr (min_le_right _ _)⟩,?_⟩
    rcases le_total a.2 b.2 with h | h
    · exact .inl fun hw ↦ (by
        have hx : 0 < a.2 - min a.2 b.2 := hw.2
        rw [min_eq_left h,sub_self] at hx
        exact lt_irrefl _ hx)
    · exact .inr fun hw ↦ (by
        have hx : 0 < b.2 - min a.2 b.2 := hw.2
        rw [min_eq_right h,sub_self] at hx
        exact lt_irrefl _ hx)

theorem evolve_valid (hs : valid s) (hr : 0 < R) (hp : live p) (t : ℝ) :
    valid (evolve R s p t) := by
  unfold evolve
  split
  · exact valid_after (obs_live _ hp) (sk_live _ hr) _ _
  · exact hs

def area (p : Proposal) := p.1*p.2

def charge (M : ℝ) (p : Proposal) : ℝ := if p.1+p.2 ≤ 2*M then area p else 0

def potential (R M : ℝ) (s : State) :=
  charge M s.1 - area s.2.1 - (s.2.2:ℝ)*(R^2+M^2)

theorem charge_bounds (M : ℝ) (hp : feasible p) :
    0 ≤ charge M p ∧ charge M p ≤ M^2 := by
  unfold charge
  split
  next h =>
    have hh := pow_le_pow_left₀ (add_nonneg hp.1 hp.2) h 2
    exact ⟨mul_nonneg hp.1 hp.2,by unfold area; linarith only [hh,sq_nonneg (p.1-p.2)]⟩
  next => exact ⟨le_rfl,sq_nonneg _⟩

theorem potential_upper (hs : valid s) (R M : ℝ) : potential R M s ≤ M^2 := by
  have ha : 0 ≤ area s.2.1 := mul_nonneg hs.2.1.1 hs.2.1.2
  exact (sub_le_self _ (by positivity)).trans
    ((sub_le_self _ ha).trans (charge_bounds M hs.1).2)

theorem move_charge (a : Proposal) (M y : ℝ) :
    charge M (move a y) = (if a.1+a.2 ≤ 2*M then (1:ℝ) else 0) * area (move a y) := by
  have he : (move a y).1 + (move a y).2 = a.1+a.2 := by simp [move]
  rw [charge,he]
  split <;> simp

theorem vanishes (hp : feasible p) (hn : ¬ live p) : area p = 0 := by
  rcases hp.1.eq_or_lt with h | h
  · rw [area,← h,zero_mul]
  have he := hp.2.eq_or_lt.resolve_right (fun k ↦ hn ⟨h,k⟩)
  rw [area,← he,mul_zero]

theorem reset_gain (hs : valid s) (h : active s) (hp : live p) (R M : ℝ) :
    potential R M s + charge M p ≤
      charge M (obs s p) - area (sk R s) - (left s : ℝ)*(R^2+M^2) := by
  have ha : charge M s.1 ≤ charge M (obs s p) := by
    unfold obs
    split
    · exact le_rfl
    next hn =>
      have he : charge M s.1 = 0 := by simp [charge,vanishes hs.1 hn]
      rw [he]
      exact (charge_bounds M ⟨hp.1.le,hp.2.le⟩).1
  by_cases hb : live s.2.1
  · have hn := hs.2.2.resolve_right (not_not.mpr hb)
    have he : charge M s.1 = 0 := by simp [charge,vanishes hs.1 hn]
    rw [potential,he,obs,ite_eq_right hn,sk,ite_eq_left hb,left,ite_eq_left hb]
    exact le_of_eq (by ring)
  · have hpos : 0 < s.2.2 := h.resolve_left hb
    have hc := (charge_bounds M (show feasible p from ⟨hp.1.le,hp.2.le⟩)).2
    rw [potential,vanishes hs.2.1 hb,sk,ite_eq_right hb,left,ite_eq_right hb,
      Nat.cast_sub hpos,Nat.cast_one]
    change _ ≤ charge M (obs s p) - R*R - _ * _
    linarith only [ha,hc]

#print axioms evolve_valid
#print axioms reset_gain
end
end KiwiLean.P5a.Crossing.Dual
