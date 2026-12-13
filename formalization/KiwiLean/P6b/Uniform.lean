import Mathlib

/-! P6b §3: from subsequential control at a selected vertex to a
simultaneous recoloring with uniformly sublinear errors. -/
namespace KiwiLean.P6b.Uniform
open Filter Topology Finset
noncomputable section

section Finite
variable {I V : Type} [Fintype I] [Nonempty I]

/-- Make one fixed choice of minimizer; it does not depend on a subsequence. -/
def choice (D : V → I → ℕ) (v : V) : I :=
  Classical.choose (Finset.exists_min_image univ (D v) univ_nonempty)

theorem choice_le (D : V → I → ℕ) (v : V) (i : I) :
    D v (choice D v) ≤ D v i :=
  (Classical.choose_spec (Finset.exists_min_image univ (D v) univ_nonempty)).2 i (mem_univ i)

variable [Fintype V]

def maxMin (D : V → I → ℕ) : ℕ :=
  univ.sup (fun v ↦ D v (choice D v))

theorem choice_le_maxMin (D : V → I → ℕ) (v : V) :
    D v (choice D v) ≤ maxMin D :=
  Finset.le_sup (f := fun u ↦ D u (choice D u)) (mem_univ v)

theorem maxMin_le_iff (D : V → I → ℕ) (t : ℕ) :
    maxMin D ≤ t ↔ ∀ v, ∃ i, D v i ≤ t := by
  constructor
  · intro h v
    exact ⟨choice D v,(choice_le_maxMin D v).trans h⟩
  · intro h
    unfold maxMin
    apply Finset.sup_le
    intro v _
    obtain ⟨i,hi⟩ := h v
    exact (choice_le D v i).trans hi

theorem worst [Nonempty V] (D : V → I → ℕ) :
    ∃ v, ∀ i, maxMin D ≤ D v i := by
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image univ
    (fun u ↦ D u (choice D u)) univ_nonempty
  have hm : maxMin D ≤ D v (choice D v) := Finset.sup_le hv
  exact ⟨v,fun i ↦ hm.trans (choice_le D v i)⟩

end Finite

/-- An elementary subsequence criterion, stated with the exact quantifiers
needed below. Strictly increasing bad indices are built recursively. -/
private theorem tendsto_zero_of_no_bad (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ b : ℝ, 0 < b → ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ j, b ≤ u (φ j)) → False) : Tendsto u atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun n ↦ hb.trans_le (hu n))
  · intro b hb
    by_contra hn
    have hex : ∀ a : ℕ, ∃ m : ℕ, a < m ∧ b ≤ u m := by
      intro a
      by_contra! hh
      exact hn ((eventually_gt_atTop a).mono (fun n hn' ↦ hh n hn'))
    choose g hg using hex
    let φ : ℕ → ℕ := fun n ↦
      Nat.rec (motive := fun _ ↦ ℕ) (g 0) (fun _ x ↦ g x) n
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun j ↦ (hg (φ j)).1)
    apply h b hb φ hφ
    intro n
    cases n with
    | zero => exact (hg 0).2
    | succ j => exact (hg (φ j)).2

section Sequences
variable {I : Type} [Fintype I] [Nonempty I]
  {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  {N : ℕ → ℕ}

/-- The outer subsequence is necessary: a single good subsequence of every
full vertex sequence would not rule out alternating good and bad orders. -/
theorem maxMin_tendsto (D : ∀ n, V n → I → ℕ)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ j, V (φ j),
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ i : I,
        Tendsto (fun j ↦ (D (φ (ψ j)) (v (ψ j)) i : ℝ) / N (φ (ψ j)))
          atTop (𝓝 0)) :
    Tendsto (fun n ↦ (maxMin (D n) : ℝ) / N n) atTop (𝓝 0) := by
  refine tendsto_zero_of_no_bad _ ?_ ?_
  · intro n
    positivity
  intro b hb φ hφ hbad
  choose v hv using fun j ↦ worst (D (φ j))
  obtain ⟨ψ,_,i,hi⟩ := h φ hφ v
  obtain ⟨j,hj⟩ := ((tendsto_order.1 hi).2 b hb).exists
  have hm : (maxMin (D (φ (ψ j))) : ℝ) / N (φ (ψ j)) ≤
      (D (φ (ψ j)) (v (ψ j)) i : ℝ) / N (φ (ψ j)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv (ψ j) i) (by positivity)
  exact (not_lt_of_ge ((hbad (ψ j)).trans hm)) hj

/-- A and B are the numbers of neighbours in the proposed part and of
missing neighbours outside it, measured against the old partition. -/
def SparseChoices (A B : ∀ n, V n → I → ℕ) (N : ℕ → ℕ) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ v : ∀ j, V (φ j),
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ i : I,
      Tendsto (fun j ↦ (A (φ (ψ j)) (v (ψ j)) i : ℝ) / N (φ (ψ j))) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (B (φ (ψ j)) (v (ψ j)) i : ℝ) / N (φ (ψ j))) atTop (𝓝 0)

theorem maxMin_add_tendsto {A B : ∀ n, V n → I → ℕ}
    (h : SparseChoices A B N) :
    Tendsto (fun n ↦ (maxMin (fun v i ↦ A n v i + B n v i) : ℝ) / N n)
      atTop (𝓝 0) := by
  refine maxMin_tendsto (V := V) (fun n v i ↦ A n v i + B n v i) ?_
  intro φ hφ v
  obtain ⟨ψ,hψ,i,hA,hB⟩ := h φ hφ v
  refine ⟨ψ,hψ,i,?_⟩
  simpa only [Nat.cast_add, add_div, add_zero] using hA.add hB

/-- A common defect budget for all vertices and both types of error. -/
theorem reassign {A B : ∀ n, V n → I → ℕ} (h : SparseChoices A B N) :
    ∃ (d : ∀ n, V n → I) (Δ : ℕ → ℕ),
      Tendsto (fun n ↦ (Δ n : ℝ) / N n) atTop (𝓝 0) ∧
      ∀ n v, A n v (d n v) + B n v (d n v) ≤ Δ n ∧
        ∀ i, A n v (d n v) + B n v (d n v) ≤ A n v i + B n v i := by
  let D (n : ℕ) (v : V n) (i : I) := A n v i + B n v i
  exact ⟨fun n ↦ choice (D n), fun n ↦ maxMin (D n), maxMin_add_tendsto h,
    fun n v ↦ ⟨choice_le_maxMin (D n) v,choice_le (D n) v⟩⟩
end Sequences

/-- If M vertices move, only their contributions can change in a fixed
classification count. Any resulting bound ≤ Δ + M stays sublinear. -/
theorem after_moves {N Δ M E : ℕ → ℕ}
    (hd : Tendsto (fun n ↦ (Δ n : ℝ) / N n) atTop (𝓝 0))
    (hm : Tendsto (fun n ↦ (M n : ℝ) / N n) atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, E n ≤ Δ n + M n) :
    Tendsto (fun n ↦ (E n : ℝ) / N n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n ↦ ((Δ n + M n : ℕ) : ℝ) / N n) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, add_div, add_zero] using hd.add hm
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun _ ↦ hb.trans_le (by positivity))
  · intro b hb
    filter_upwards [he,(tendsto_order.1 hh).2 b hb] with n hn hu
    have hh' : (E n : ℝ) ≤ ((Δ n + M n : ℕ) : ℝ) := by exact_mod_cast hn
    exact (div_le_div_of_nonneg_right hh' (show (0 : ℝ) ≤ N n by positivity)).trans_lt hu

#print axioms maxMin_le_iff
#print axioms maxMin_tendsto
#print axioms maxMin_add_tendsto
#print axioms reassign
#print axioms after_moves
end
end KiwiLean.P6b.Uniform
