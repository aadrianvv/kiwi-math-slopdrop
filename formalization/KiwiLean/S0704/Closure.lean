import KiwiLean.S0704.Basic
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace KiwiLean.S0704

def proj : State → Diamond
  | .stateA _ => .o
  | .stateB .O => .o
  | .stateB .a1 => .a
  | .stateB .a2 => .a
  | .stateB .a3 => .a
  | .stateB .Bb => .b
  | .stateB .T => .t

theorem proj_monotone : Monotone proj := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [proj, LE.le, dle, ule, sle]

def delta (F : State → State) : Matrix State State ℚ :=
  fun x y => if F x = y then 1 else 0

def projected (F : State → State) (d : Diamond) : Diamond :=
  proj (F (.stateA d))

theorem projected_monotone (F : State → State) (hF : Monotone F) :
    Monotone (projected F) := by
  intro d e h
  apply proj_monotone
  apply hF
  exact h

theorem delta_Bb (F : State → State) (x : State) :
    delta F x (.stateB .Bb) = if proj (F x) = .b then 1 else 0 := by
  unfold delta
  generalize F x = z
  cases z with
  | stateA d => cases d <;> simp [proj]
  | stateB u => cases u <;> simp [proj]

theorem delta_T (F : State → State) (x : State) :
    delta F x (.stateB .T) = if proj (F x) = .t then 1 else 0 := by
  unfold delta
  generalize F x = z
  cases z with
  | stateA d => cases d <;> simp [proj]
  | stateB u => cases u <;> simp [proj]

theorem delta_clones (F : State → State) (x : State) :
    delta F x (.stateB .a1) + delta F x (.stateB .a2) + delta F x (.stateB .a3) =
      if proj (F x) = .a then 1 else 0 := by
  unfold delta
  generalize F x = z
  cases z with
  | stateA d => cases d <;> simp [proj]
  | stateB u => cases u <;> simp [proj]

def diamondObstruction (G : Diamond → Diamond) : ℚ :=
  (if G .o = .b then 1 else 0) + (if G .b = .a then 1 else 0) -
    (if G .a = .b then 1 else 0) - (if G .t = .a then 1 else 0) -
    (if G .t = .t then 1 else 0)

theorem obstruction_delta (F : State → State) :
    obstruction (delta F) = diamondObstruction (projected F) := by
  simp only [obstruction, diamondObstruction, projected, delta_Bb, delta_clones, delta_T]
  abel

theorem eq_b_or_t_of_b_le {x : Diamond} (h : Diamond.b ≤ x) :
    x = Diamond.b ∨ x = Diamond.t := by
  cases x <;> simp_all [LE.le, dle]

theorem eq_a_or_t_of_a_le {x : Diamond} (h : Diamond.a ≤ x) :
    x = Diamond.a ∨ x = Diamond.t := by
  cases x <;> simp_all [LE.le, dle]

theorem eq_t_of_t_le {x : Diamond} (h : Diamond.t ≤ x) : x = Diamond.t := by
  cases x <;> simp_all [LE.le, dle]

theorem diamondObstruction_le (G : Diamond → Diamond) (hG : Monotone G) :
    diamondObstruction G ≤ 0 := by
  have hdisj : ¬(G Diamond.o = Diamond.b ∧ G Diamond.b = Diamond.a) := by
    rintro ⟨ho, hb⟩
    have h := hG (show Diamond.o ≤ Diamond.b by decide)
    rw [ho, hb] at h
    exact (by decide : ¬Diamond.b ≤ Diamond.a) h
  have hleft : G Diamond.o = Diamond.b → G Diamond.a = Diamond.b ∨ G Diamond.t = Diamond.t := by
    intro ho
    have ha : Diamond.b ≤ G Diamond.a := by
      have h := hG (show Diamond.o ≤ Diamond.a by decide)
      rw [ho] at h
      exact h
    rcases eq_b_or_t_of_b_le ha with ha | ha
    · exact Or.inl ha
    · right
      apply eq_t_of_t_le
      have h := hG (show Diamond.a ≤ Diamond.t by decide)
      rw [ha] at h
      exact h
  have hright : G Diamond.b = Diamond.a → G Diamond.t = Diamond.a ∨ G Diamond.t = Diamond.t := by
    intro hb
    apply eq_a_or_t_of_a_le
    have h := hG (show Diamond.b ≤ Diamond.t by decide)
    rw [hb] at h
    exact h
  by_cases ho : G Diamond.o = Diamond.b
  · by_cases hb : G Diamond.b = Diamond.a
    · exact (hdisj ⟨ho, hb⟩).elim
    · rcases hleft ho with ha | ht
      · simp [diamondObstruction, ho, hb, ha]
        split_ifs <;> norm_num
      · simp [diamondObstruction, ho, hb, ht]
        split_ifs <;> norm_num
  · by_cases hb : G Diamond.b = Diamond.a
    · rcases hright hb with ha | ht
      · simp [diamondObstruction, ho, hb, ha]
        split_ifs <;> norm_num
      · simp [diamondObstruction, ho, hb, ht]
        split_ifs <;> norm_num
    · simp [diamondObstruction, ho, hb]
      split_ifs <;> norm_num

def Realizable (Q : Matrix State State ℚ) : Prop :=
  ∃ (n : ℕ) (F : Fin n → State → State) (w : Fin n → ℚ),
    (∀ i, Monotone (F i)) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    ∀ x y, Q x y = ∑ i, w i * if F i x = y then 1 else 0

theorem obstruction_weighted (n : ℕ) (F : Fin n → State → State) (w : Fin n → ℚ) :
    obstruction (fun x y => ∑ i, w i * delta (F i) x y) =
      ∑ i, w i * obstruction (delta (F i)) := by
  simp only [obstruction, delta, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

theorem not_realizable : ¬Realizable P := by
  rintro ⟨n, F, w, hF, hw, _hsum, hP⟩
  have hmatrix : P = fun x y => ∑ i, w i * delta (F i) x y := by
    ext x y
    simpa [delta] using hP x y
  have hweighted : obstruction P = ∑ i, w i * obstruction (delta (F i)) := by
    rw [hmatrix]
    exact obstruction_weighted n F w
  have hnonpos : (∑ i, w i * obstruction (delta (F i))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hw i)
    rw [obstruction_delta]
    exact diamondObstruction_le _ (projected_monotone _ (hF i))
  rw [obstruction_P] at hweighted
  linarith

theorem s0704_ranked_closure :
    Fintype.card State = 10 ∧
      (∀ x y, 0 < P x y) ∧
      RowStochastic P ∧
      DownwardMobius P ∧
      UpwardMobius P ∧
      StochasticMonotone P ∧
      ¬Realizable P := by
  refine ⟨?_, P_positive, P_rowStochastic, downward_P, upward_P,
    stochastic_P, not_realizable⟩
  decide +kernel


#print axioms KiwiLean.S0704.M_mul_zeta
#print axioms KiwiLean.S0704.zeta_mul_M
#print axioms KiwiLean.S0704.Pnum_positive
#print axioms KiwiLean.S0704.Pnum_rowSums
#print axioms KiwiLean.S0704.downward_scaled
#print axioms KiwiLean.S0704.upward_scaled
#print axioms KiwiLean.S0704.stochastic_scaled
#print axioms KiwiLean.S0704.P_positive
#print axioms KiwiLean.S0704.P_rowStochastic
#print axioms KiwiLean.S0704.downward_P
#print axioms KiwiLean.S0704.upward_P
#print axioms KiwiLean.S0704.stochastic_P
#print axioms KiwiLean.S0704.proj_monotone
#print axioms KiwiLean.S0704.diamondObstruction_le
#print axioms KiwiLean.S0704.obstruction_P
#print axioms KiwiLean.S0704.not_realizable
#print axioms KiwiLean.S0704.card_state
#print axioms KiwiLean.S0704.s0704_ranked_closure

end KiwiLean.S0704
