import KiwiLean.P5e.Cooldown

/-! Any witness with successive gaps of at least M forces the greedy
cooldown register to count at least that many visits. -/
namespace KiwiLean.P5e.Cooldown
open Real MeasureTheory
noncomputable section

def Spaced (a : ℝ) (M k N : ℕ) (c : Plane) (X : Trajectory) : Prop :=
  ∃ t : ℕ → ℕ, (∀ j < k, t j ≤ N ∧ radial (X (t j)-c) ≤ a) ∧
    ∀ j, j+1 < k → t j+M ≤ t (j+1)

def ready (z : State) (j w : ℕ) := j < z.1 ∨ (j ≤ z.1 ∧ z.2 ≤ w)

variable {a h : ℝ} {M k N : ℕ} {c : Plane}

theorem tick_mono (z : State) (x : Plane) : z.1 ≤ (tick N (trigger a M c z x)).1 := by
  unfold trigger
  split <;> simp [tick]

theorem tick_ready {z : State} {j w : ℕ} (hr : ready z j (w+1)) (x : Plane) :
    ready (tick N (trigger a M c z x)) j w := by
  unfold trigger
  split
  · exact Or.inl (Nat.lt_succ_of_le (hr.elim (fun h ↦ h.le) (fun h ↦ h.1)))
  · rcases hr with h | ⟨h,h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,Nat.sub_le_iff_le_add.mpr ((min_le_left _ _).trans h')⟩

theorem tick_hit {z : State} {x : Plane} {j : ℕ} (hr : ready z j 0)
    (hx : radial (x-c) ≤ a) : j < (tick N (trigger a M c z x)).1 := by
  rcases hr with h | ⟨h,h'⟩
  · exact h.trans_le (tick_mono _ _)
  rw [trigger,ite_eq_left ⟨Nat.eq_zero_of_le_zero h',hx⟩]
  exact Nat.lt_succ_of_le h

variable (H : Mesh a h N) (hm : (M:ℝ)*h = a)
include H hm

theorem witness (k : ℕ) (c : Plane) (X : Trajectory) (hx : Spaced a M k N c X) :
    k ≤ ((machine H hm k c).run X (N+1)).1 := by
  obtain ⟨t,ht,hgap⟩ := hx
  let z := (machine H hm k c).run X
  have hp : 0 < M := Nat.pos_of_ne_zero (fun he ↦ by
    have hh := H.radius
    simp [he] at hm
    linarith)
  have he (i : ℕ) : z (i+1) = tick N (trigger a M c (z i) (X i)) := rfl
  have hmono : Monotone (fun i ↦ (z i).1) := by
    refine monotone_nat_of_le_succ fun i ↦ ?_
    exact tick_mono _ _
  have hlag (i : ℕ) : (z i).2 < M := by
    induction i with
    | zero => exact hp
    | succ i ih =>
      rw [he,trigger]
      split <;> simp only [tick] <;> omega
  have hwait (j i t : ℕ) (hit : i ≤ t) (hs : ready (z i) j (t-i)) :
      ready (z t) j 0 := by
    have hw (r : ℕ) (hl : i ≤ r) (hu : r ≤ t) : ready (z r) j (t-r) := by
      induction r,hl using Nat.le_induction with
      | base => exact hs
      | succ r _ ih =>
        have hh := ih (by omega)
        rw [show t-r = t-(r+1)+1 by omega] at hh
        rw [he]
        exact tick_ready hh _
    simpa using hw t hit le_rfl
  have hcount (j : ℕ) (hj : j < k) : j < (z (t j+1)).1 := by
    rw [he]
    refine tick_hit ?_ (ht j hj).2
    induction j with
    | zero => exact hwait 0 0 (t 0) (Nat.zero_le _) (Or.inr ⟨Nat.zero_le _,Nat.zero_le _⟩)
    | succ j ih =>
      have hh := tick_hit (N := N) (M := M) (ih (by omega)) (ht j (by omega)).2
      rw [← he] at hh
      have hg := hgap j hj
      exact hwait _ (t j+1) _ (by omega) (Or.inr ⟨Nat.succ_le_of_lt hh,
        by have := hlag (t j+1); omega⟩)
  change k ≤ (z (N+1)).1
  by_cases hk : k = 0
  · omega
  have hh := hcount (k-1) (by omega)
  exact (show k ≤ (z (t (k-1)+1)).1 by omega).trans
    (hmono (Nat.succ_le_succ (ht _ (by omega)).1))

theorem spaced_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Trajectory} (G : GaussianMesh h N X μ)
    (k : ℕ) (c : Plane) :
    μ.real {ω | Spaced a M k N c (X ω)} ≤ exp 1 * (score a ^ k * budget a) :=
  count_tail H hm G k c {x | Spaced a M k N c x} (fun x hx ↦ witness H hm k c x hx)

#print axioms spaced_bound
end
end KiwiLean.P5e.Cooldown