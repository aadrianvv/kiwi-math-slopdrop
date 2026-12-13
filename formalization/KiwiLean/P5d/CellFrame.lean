import KiwiLean.P5d.CellCover
import KiwiLean.P5d.DiscreteBlocks

/-! A finite ordered frame pairs selected physical cells with all
cells of an auxiliary uniform partition. This is the deterministic
recursion used to construct the compact restriction. -/
namespace KiwiLean.P5d.Tree
open Finset
noncomputable section

variable {d Q P M K i j u v : ℕ} {f : WalkPath d}

def margin (Q : ℕ) := (Real.sqrt Q)⁻¹

def Apart (f : WalkPath d) (Q i j : ℕ) :=
  i+2 ≤ j ∧ ∀ x ∈ cell Q i, ∀ y ∈ cell Q j, ∀ r, f x r + margin Q < f y r

theorem margin_nonneg (Q : ℕ) : 0 ≤ margin Q := by unfold margin; positivity

theorem Apart.strict (h : Apart f Q i j) {x y : ↥unitInterval}
    (hx : x ∈ cell Q i) (hy : y ∈ cell Q j) : StrictStep (f x) (f y) :=
  fun r ↦ (le_add_of_nonneg_right (margin_nonneg Q)).trans_lt (h.2 _ hx _ hy r)

theorem margin_anti (hM : 0 < M) : margin (Q*M) ≤ margin Q := by
  rcases Nat.eq_zero_or_pos Q with rfl|hq
  · simp [margin]
  unfold margin
  apply inv_anti₀ (by positivity)
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hM))

structure Frame (f : WalkPath d) (Q P : ℕ) where
  loc : ℕ → ℕ
  bound : ∀ i < P, loc i < Q
  apart : ∀ i j, i < j → j < P → Apart f Q (loc i) (loc j)

def Split (f : WalkPath d) (Q M K : ℕ) :=
  ∀ b < Q, ∃ t : ℕ → ℕ, (∀ i < K, t i < M) ∧
    ∀ i j, i < j → j < K → Apart f (Q*M) (M*b+t i) (M*b+t j)

def base (f : WalkPath d) (hQ : 0 < Q) : Frame f Q 1 where
  loc := fun _ ↦ 0
  bound := fun _ _ ↦ hQ
  apart := fun _ _ _ _ ↦ by omega

theorem child_subset (hM : 0 < M) (hu : u < M) :
    cell (Q*M) (M*i+u) ⊆ cell Q i := by
  intro t ht
  have hh := cell_parent hM ht
  rwa [Nat.add_comm,Nat.add_mul_div_left _ _ hM,Nat.div_eq_of_lt hu,zero_add] at hh

theorem child_bound (hi : i < Q) (hu : u < M) : M*i+u < Q*M := by
  have hh := Nat.mul_le_mul_left M (show i+1 ≤ Q from hi)
  rw [Nat.mul_succ,Nat.mul_comm M Q] at hh
  omega

theorem Apart.sub (h : Apart f Q i j) (hu : u < M) (hv : v < M) :
    Apart f (Q*M) (M*i+u) (M*j+v) := by
  have hm := Nat.zero_le _ |>.trans_lt hu
  constructor
  · have hh := Nat.mul_le_mul_left M h.1
    rw [Nat.mul_add,Nat.mul_two] at hh
    omega
  · exact fun x hx y hy r ↦ (add_le_add le_rfl (margin_anti hm)).trans_lt
      (h.2 x (child_subset hm hu hx) y (child_subset hm hv hy) r)

def Frame.rect (A : Frame f Q P) : Set (↥unitInterval × ↥unitInterval) :=
  ⋃ i : Fin P, (cell Q (A.loc i.val)) ×ˢ (cell P i.val)

theorem Frame.mem_rect (A : Frame f Q P) {x y : ↥unitInterval} :
    (x,y) ∈ A.rect ↔ ∃ i < P, x ∈ cell Q (A.loc i) ∧ y ∈ cell P i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact ⟨i.val,i.isLt,hi⟩
  · rintro ⟨i,hi,hx,hy⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx,hy⟩

theorem Frame.refine (A : Frame f Q P) (hM : 0 < M) (hK : 0 < K) (h : Split f Q M K) :
    ∃ B : Frame f (Q*M) (P*K), B.rect ⊆ A.rect := by
  choose! t ht ha using h
  let loc (i : ℕ) := M * A.loc (i/K) + t (A.loc (i/K)) (i%K)
  have hdiv (i : ℕ) (hi : i < P*K) := (Nat.div_lt_iff_lt_mul hK).mpr hi
  have hloc (i : ℕ) (hi : i < P*K) : A.loc (i/K) < Q := A.bound _ (hdiv i hi)
  have ht' (i : ℕ) (hi : i < P*K) : t (A.loc (i/K)) (i%K) < M :=
    ht _ (hloc i hi) _ (Nat.mod_lt i hK)
  have hl (i : ℕ) (hi : i < P*K) : loc i < Q*M := child_bound (hloc i hi) (ht' i hi)
  have hp (i j : ℕ) (hij : i < j) (hj : j < P*K) : Apart f (Q*M) (loc i) (loc j) := by
    have hi := hij.trans hj
    have hle : i/K ≤ j/K := Nat.div_le_div_right hij.le
    rcases hle.eq_or_lt with he|he
    · have hmod : i%K < j%K := by
        have h₁ := Nat.mod_add_div i K
        have h₂ := Nat.mod_add_div j K
        rw [he] at h₁
        omega
      unfold loc
      rw [he]
      exact ha _ (hloc j hj) _ _ hmod (Nat.mod_lt j hK)
    · exact (A.apart _ _ he (hdiv j hj)).sub (ht' i hi) (ht' j hj)
  let B : Frame f (Q*M) (P*K) := ⟨loc,hl,hp⟩
  refine ⟨B,?_⟩
  rintro ⟨x,y⟩ hx
  obtain ⟨i,hi,hx,hy⟩ := B.mem_rect.mp hx
  exact A.mem_rect.mpr ⟨i/K,hdiv i hi,child_subset hM (ht' i hi) hx,cell_parent hK hy⟩

#print axioms Frame.refine
end
end KiwiLean.P5d.Tree
