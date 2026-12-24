import KiwiLean.P5e.TubeDEuclidean

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

structure Direction (d : ℕ) where
  K : Set (Ambient d)
  v : Ambient d
  cone : Pointed K
  inside : v ∈ K
  nonzero : v ≠ 0

def Ladder (Q : Direction d) (x : Path d) (n : ℕ) (u : ℕ → ℝ≥0) : Prop :=
  (∀ i < n, u i ≤ u (i+1)) ∧ ∀ i < n, toEuclidean d (x (u (i+1))-x (u i))-Q.v ∈ Q.K

def Anchored (Q : Direction d) (x : Path d) (s t : ℝ≥0) (n : ℕ) : Prop :=
  ∃ u, u 0 = s ∧ u n = t ∧ Ladder Q x n u

def score (Q : Direction d) (x : Path d) (s t : ℝ≥0) : ℕ :=
  sSup {n : ℕ | n = 0 ∨ Anchored Q x s t n}

variable {Q : Direction d} {x y : Path d} {s t r : ℝ≥0} {n m i j : ℕ} {u : ℕ → ℝ≥0}

theorem Ladder.mono (h : Ladder Q x n u) (hij : i ≤ j) (hj : j ≤ n) : u i ≤ u j := by
  induction hij with
  | refl => exact le_rfl
  | @step j hij ih => exact (ih (by omega)).trans (h.1 j hj)

theorem Ladder.rise (h : Ladder Q x n u) (hi : i ≤ n) :
    toEuclidean d (x (u i)-x (u 0)) - (i:ℝ) • Q.v ∈ Q.K := by
  induction i with
  | zero => simpa using Q.cone.zero
  | succ i ih =>
    have hh := Q.cone.add_mem (ih (by omega)) (h.2 i hi)
    rw [Nat.cast_succ,add_smul,one_smul]
    rw [show toEuclidean d (x (u (i+1))-x (u 0)) - ((i:ℝ) • Q.v + Q.v) =
        (toEuclidean d (x (u i)-x (u 0)) - (i:ℝ) • Q.v) +
          (toEuclidean d (x (u (i+1))-x (u i))-Q.v) by simp only [map_sub]; abel]
    exact hh

theorem Anchored.before (h : Anchored Q x s t n) : s ≤ t := by
  obtain ⟨u,rfl,rfl,hu⟩ := h
  exact hu.mono (Nat.zero_le n) le_rfl

theorem Anchored.rise (h : Anchored Q x s t n) :
    toEuclidean d (x t-x s) - (n:ℝ) • Q.v ∈ Q.K := by
  obtain ⟨u,rfl,rfl,hu⟩ := h
  exact hu.rise le_rfl

theorem Anchored.refl (Q : Direction d) (x : Path d) (s : ℝ≥0) : Anchored Q x s s 0 :=
  ⟨fun _ => s,rfl,rfl,by simp [Ladder]⟩

theorem Anchored.single (st : s ≤ t) (h : toEuclidean d (x t-x s) - Q.v ∈ Q.K) :
    Anchored Q x s t 1 := by
  refine ⟨fun i => if i = 0 then s else t,by simp,by simp,?_,?_⟩
  · intro i hi
    have := Nat.lt_one_iff.mp hi
    subst i
    simpa using st
  · intro i hi
    have := Nat.lt_one_iff.mp hi
    subst i
    simpa using h

theorem Anchored.append (h : Anchored Q x s t n) (g : Anchored Q x t r m) :
    Anchored Q x s r (n+m) := by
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
  · intro i hi
    rcases lt_or_ge i n with h|h
    · rw [he _ h.le,he _ h]; exact hu₂ i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_assoc,hf,hf]
    exact hv₂ j (by omega)

theorem Anchored.reindex (h : Anchored Q x s t n) {φ : ℝ≥0 → ℝ≥0} (hm : Monotone φ)
    (v : VectorD d) (he : ∀ z, s ≤ z → z ≤ t → y (φ z) = x z + v) :
    Anchored Q y (φ s) (φ t) n := by
  obtain ⟨u,rfl,rfl,hu⟩ := h
  refine ⟨φ ∘ u,rfl,rfl,fun i hi => hm (hu.1 i hi),?_⟩
  have hh (i : ℕ) (hi : i ≤ n) := he (u i) (hu.mono (Nat.zero_le _) hi) (hu.mono hi le_rfl)
  intro i hi
  rw [Function.comp_apply,Function.comp_apply,hh _ hi.le,hh _ hi,add_sub_add_right_eq_sub]
  exact hu.2 i hi

theorem score_bdd (Q : Direction d) (x : Path d) (s t : ℝ≥0) :
    BddAbove {n : ℕ | n = 0 ∨ Anchored Q x s t n} := by
  obtain ⟨f,hf,hv⟩ := Q.cone.separate Q.inside Q.nonzero
  obtain ⟨N,hN⟩ := exists_nat_gt (f (toEuclidean d (x t-x s))/f Q.v)
  refine ⟨N,?_⟩
  intro n hn
  rcases hn with rfl|h
  · exact Nat.zero_le _
  have hh := hf _ h.rise
  rw [map_sub,map_smul,smul_eq_mul] at hh
  exact Nat.cast_le (α := ℝ) |>.mp (((le_div_iff₀ hv).mpr (sub_nonneg.mp hh)).trans hN.le)

theorem Anchored.le_score (h : Anchored Q x s t n) : n ≤ score Q x s t :=
  le_csSup (score_bdd Q _ _ _) (Or.inr h)

theorem score_spec (Q : Direction d) (x : Path d) (s t : ℝ≥0) :
    score Q x s t = 0 ∨ Anchored Q x s t (score Q x s t) :=
  Nat.sSup_mem (show {n : ℕ | n = 0 ∨ Anchored Q x s t n}.Nonempty from ⟨0,.inl rfl⟩)
    (score_bdd Q _ _ _)

theorem Anchored.maximal (h : Anchored Q x s t n) : Anchored Q x s t (score Q x s t) := by
  rcases score_spec Q x s t with he|ha
  · have hh : n = score Q x s t := by have := h.le_score; omega
    rwa [← hh]
  exact ha

theorem Anchored.concat_score (h : Anchored Q x s t n) (g : Anchored Q x t r m) :
    score Q x s t + score Q x t r ≤ score Q x s r :=
  (h.maximal.append g.maximal).le_score

#print axioms Anchored.concat_score
#print axioms Anchored.reindex

end
end KiwiLean.P5e.KBonus
