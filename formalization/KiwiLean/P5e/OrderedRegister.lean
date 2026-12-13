import KiwiLean.P5e.HeatGauge

/-! A deterministic greedy register for ordered mesh hits. We charge
nothing for the first target; subsequent pending targets carry an
excessive price. Advancing on a hit can only decrease that price. -/
namespace KiwiLean.P5e
open MeasureTheory
noncomputable section

def Separated (a : ℝ) (k : ℕ) (c : ℕ → Plane) : Prop :=
  ∀ j < k, 9*a ≤ radial (c j - c (j+1))

def advance (a : ℝ) (k : ℕ) (c : ℕ → Plane) (j : ℕ) (x : Plane) :=
  if j ≤ k ∧ radial (x-c j) ≤ a then j+1 else j

def cursor (a : ℝ) (k : ℕ) (c X : ℕ → Plane) : ℕ → ℕ
  | 0 => 0
  | i+1 => advance a k c (cursor a k c X i) (X i)

/-- Any ordered visits to all k+1 disks, not necessarily first hits. -/
def Ordered (a : ℝ) (k N : ℕ) (c X : ℕ → Plane) : Prop :=
  ∃ t : ℕ → ℕ, (∀ j < k, t j < t (j+1)) ∧ t k ≤ N ∧
    ∀ j ≤ k, radial (X (t j) - c j) ≤ a

def token (N k : ℕ) (a h : ℝ) (c : ℕ → Plane) (j : ℕ) (x : Plane) :=
  if j = 0 then q N a h ^ k
  else if j ≤ k then q N a h ^ (k-j) * gauge N a h (x-c j)
  else 1

variable {a h : ℝ} {N k : ℕ} {c : ℕ → Plane}

theorem cursor_mono (a : ℝ) (k : ℕ) (c X : ℕ → Plane) :
    Monotone (cursor a k c X) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [cursor,advance]
  split <;> omega

theorem Ordered.finished {X : ℕ → Plane} (ho : Ordered a k N c X) :
    k < cursor a k c X (N+1) := by
  obtain ⟨t,ht,hn,hc⟩ := ho
  have hh (j : ℕ) (hj : j ≤ k) : j < cursor a k c X (t j+1) := by
    induction j with
    | zero =>
      rw [cursor,advance]
      split
      · omega
      next h => by_contra! h'; exact h (by rw [Nat.eq_zero_of_le_zero h']; exact ⟨hj,hc _ hj⟩)
    | succ j ih =>
      have he := (ih (by omega)).trans_le
        (cursor_mono a k c X (show t j+1 ≤ t (j+1) from ht j hj))
      rw [cursor,advance]
      split
      · omega
      next h =>
        by_contra! h'
        exact h (by rw [show cursor a k c X (t (j+1)) = j+1 by omega]; exact ⟨hj,hc _ hj⟩)
  exact (hh k le_rfl).trans_le (cursor_mono a k c X (Nat.succ_le_succ hn))

theorem Separated.next {x : Plane} {j : ℕ} (hs : Separated a k c)
    (hj : j < k) (hx : radial (x-c j) ≤ a) : 4*a ≤ radial (x-c (j+1)) := by
  have he := hs j hj
  simp only [radial,Prod.fst_sub,Prod.snd_sub] at he hx ⊢
  linarith only [he,hx,sq_nonneg (2*(x.1-(c j).1)+(x.1-(c (j+1)).1)),
    sq_nonneg (2*(x.2-(c j).2)+(x.2-(c (j+1)).2))]

theorem token_measurable (N k : ℕ) (a h : ℝ) (c : ℕ → Plane) (j : ℕ) :
    Measurable (token N k a h c j) := by
  unfold token
  by_cases hz : j = 0
  · simp only [ite_eq_left hz]; exact measurable_const
  simp only [ite_eq_right hz]
  by_cases hj : j ≤ k
  · simp only [ite_eq_left hj]
    exact measurable_const.mul ((gauge_measurable N a h).comp
      (measurable_id.sub measurable_const))
  simp only [ite_eq_right hj]; exact measurable_const

namespace Mesh
variable (H : Mesh a h N)
include H

theorem token_bound (k : ℕ) (c : ℕ → Plane) (j : ℕ) (x : Plane) :
    0 ≤ token N k a h c j x ∧ token N k a h c j x ≤ cap N a h := by
  unfold token
  split
  · exact ⟨pow_nonneg H.q_pos.le _,(pow_le_one₀ H.q_pos.le H.q_le).trans H.cap_ge⟩
  split
  · have hh := H.gauge_bound (x-c j)
    exact ⟨mul_nonneg (pow_nonneg H.q_pos.le _) hh.1,
      (mul_le_of_le_one_left hh.1 (pow_le_one₀ H.q_pos.le H.q_le)).trans hh.2⟩
  · exact ⟨zero_le_one,H.cap_ge⟩

theorem token_advance (hs : Separated a k c) (j : ℕ) (x : Plane) :
    token N k a h c (advance a k c j x) x ≤ token N k a h c j x := by
  rw [advance]
  split
  next hh =>
    have hu : q N a h ^ (k-j) ≤ token N k a h c j x := by
      unfold token
      split
      next hz => simp [hz]
      rw [ite_eq_left hh.1]
      exact le_mul_of_one_le_right (pow_nonneg H.q_pos.le _) (H.gauge_inside hh.2)
    refine le_trans ?_ hu
    rw [token,ite_eq_right (Nat.succ_ne_zero _)]
    split
    next hj =>
      refine (mul_le_mul_of_nonneg_left (H.gauge_outside (hs.next hj hh.2))
        (pow_nonneg H.q_pos.le _)).trans_eq ?_
      rw [← pow_succ,show k-(j+1)+1 = k-j by omega]
    next hj => rw [show k-j = 0 by omega,pow_zero]
  · exact le_rfl

theorem token_average (k : ℕ) (c : ℕ → Plane) (j : ℕ) (x : Plane) :
    decay h * (∫ y, token N k a h c j (x+y) ∂planar h) ≤ token N k a h c j x := by
  unfold token
  by_cases hz : j = 0
  · simp only [ite_eq_left hz,integral_const,probReal_univ,one_smul]
    exact mul_le_of_le_one_left (pow_nonneg H.q_pos.le _) (decay_le H.pos)
  simp only [ite_eq_right hz]
  by_cases hj : j ≤ k
  · simp only [ite_eq_left hj,show ∀ y : Plane, x+y-c j = x-c j+y by intro y; rw [sub_add_eq_add_sub]]
    rw [integral_const_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (H.gauge_average _) (pow_nonneg H.q_pos.le _)
  simp only [ite_eq_right hj,integral_const,probReal_univ,one_smul,mul_one]
  exact decay_le H.pos

end Mesh
#print axioms Ordered.finished
#print axioms Mesh.token_advance
#print axioms Mesh.token_average
end
end KiwiLean.P5e