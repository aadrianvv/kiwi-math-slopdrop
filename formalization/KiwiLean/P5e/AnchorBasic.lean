import KiwiLean.P5e.RestartPath

/-! A chain records the number of steps, not the number of vertices.
Coincident times are harmless to allow in the topology: a unit gain
in either coordinate already forces strict time increase. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory Restart KiwiLean.P5d
open scoped NNReal
noncomputable section

def Ladder (x : Path) (n : ℕ) (u : ℕ → ℝ≥0) : Prop :=
  (∀ i < n, u i ≤ u (i+1)) ∧ ∀ i < n, ∀ c, x (u i) c + 1 ≤ x (u (i+1)) c

def Anchored (x : Path) (s t : ℝ≥0) (n : ℕ) : Prop :=
  ∃ u, u 0 = s ∧ u n = t ∧ Ladder x n u

def score (x : Path) (s t : ℝ≥0) : ℕ :=
  sSup {n : ℕ | n = 0 ∨ Anchored x s t n}

variable {x y : Path} {s t r : ℝ≥0} {n m i j : ℕ} {u : ℕ → ℝ≥0}

theorem Ladder.mono (h : Ladder x n u) (hij : i ≤ j) (hj : j ≤ n) : u i ≤ u j := by
  induction hij with
  | refl => exact le_rfl
  | @step j hij ih => exact (ih (by omega)).trans (h.1 j hj)

theorem Ladder.rise (h : Ladder x n u) (hi : i ≤ n) (c : Fin 2) :
    x (u 0) c + (i:ℝ) ≤ x (u i) c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact (add_le_add (ih (by omega)) le_rfl).trans (h.2 i hi c)

theorem Anchored.before (h : Anchored x s t n) : s ≤ t := by
  obtain ⟨u,rfl,rfl,hu⟩ := h
  exact hu.mono (Nat.zero_le n) le_rfl

theorem Anchored.rise (h : Anchored x s t n) (c : Fin 2) :
    x s c + (n:ℝ) ≤ x t c := by
  obtain ⟨u,rfl,rfl,hu⟩ := h
  exact hu.rise le_rfl c

theorem Anchored.refl (x : Path) (s : ℝ≥0) : Anchored x s s 0 :=
  ⟨fun _ ↦ s,rfl,rfl,by simp [Ladder]⟩

theorem Anchored.single (st : s ≤ t) (h : ∀ c, x s c + 1 ≤ x t c) : Anchored x s t 1 := by
  refine ⟨fun i ↦ if i = 0 then s else t,by simp,by simp,?_,?_⟩
  · intro i hi
    have := Nat.lt_one_iff.mp hi
    subst i
    simpa using st
  · intro i hi
    have := Nat.lt_one_iff.mp hi
    subst i
    simpa using h

theorem Anchored.append (h : Anchored x s t n) (g : Anchored x t r m) :
    Anchored x s r (n+m) := by
  obtain ⟨u,hu,hu',hu₁,hu₂⟩ := h
  obtain ⟨v,hv,hv',hv₁,hv₂⟩ := g
  let w (i : ℕ) := if i ≤ n then u i else v (i-n)
  have he (i : ℕ) (hi : i ≤ n) : w i = u i := ite_eq_left hi
  have hf (i : ℕ) : w (n+i) = v i := by
    cases i with
    | zero => rw [Nat.add_zero,he _ le_rfl,hu',hv]
    | succ i => simp [w]
  refine ⟨w,by rw [he _ (Nat.zero_le _),hu],by rw [hf,hv'],?_,?_⟩
  · intro i hi
    rcases lt_or_ge i n with h|h
    · rw [he _ h.le,he _ h]; exact hu₁ i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_assoc,hf,hf]
    exact hv₁ j (by omega)
  · intro i hi c
    rcases lt_or_ge i n with h|h
    · rw [he _ h.le,he _ h]; exact hu₂ i h c
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_assoc,hf,hf]
    exact hv₂ j (by omega) c

theorem Anchored.reindex (h : Anchored x s t n) {φ : ℝ≥0 → ℝ≥0} (hm : Monotone φ)
    (v : VectorD 2) (he : ∀ z, s ≤ z → z ≤ t → ∀ c, y (φ z) c = x z c + v c) :
    Anchored y (φ s) (φ t) n := by
  obtain ⟨u,rfl,rfl,hu⟩ := h
  refine ⟨φ ∘ u,rfl,rfl,fun i hi ↦ hm (hu.1 i hi),?_⟩
  have hh (i : ℕ) (hi : i ≤ n) := he (u i) (hu.mono (Nat.zero_le _) hi) (hu.mono hi le_rfl)
  intro i hi c
  rw [Function.comp_apply,Function.comp_apply,hh _ hi.le,hh _ hi]
  linarith only [hu.2 i hi c]

theorem score_bdd (x : Path) (s t : ℝ≥0) :
    BddAbove {n : ℕ | n = 0 ∨ Anchored x s t n} := by
  obtain ⟨N,hN⟩ := exists_nat_gt (x t 0 - x s 0)
  refine ⟨N,?_⟩
  intro n hn
  rcases hn with rfl|h
  · exact Nat.zero_le _
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [h.rise 0,hN])

theorem Anchored.le_score (h : Anchored x s t n) : n ≤ score x s t :=
  le_csSup (score_bdd _ _ _) (Or.inr h)

theorem score_spec (x : Path) (s t : ℝ≥0) :
    score x s t = 0 ∨ Anchored x s t (score x s t) :=
  Nat.sSup_mem (show {n : ℕ | n = 0 ∨ Anchored x s t n}.Nonempty from ⟨0,.inl rfl⟩)
    (score_bdd _ _ _)

theorem Anchored.maximal (h : Anchored x s t n) : Anchored x s t (score x s t) := by
  rcases score_spec x s t with he|ha
  · have hh : n = score x s t := by have := h.le_score; omega
    rwa [← hh]
  exact ha

theorem Anchored.concat_score (h : Anchored x s t n) (g : Anchored x t r m) :
    score x s t + score x t r ≤ score x s r :=
  (h.maximal.append g.maximal).le_score

#print axioms Anchored.concat_score
#print axioms Anchored.reindex
end
end KiwiLean.P5e.Bonus