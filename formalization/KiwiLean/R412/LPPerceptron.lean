import KiwiLean.R412.LPVector

/-!
# R412: the exact perceptron subroutine and a thin row

If every one of T steps used a violated row of norm at most two,
the sum has squared norm at most 4T. A row selected at least T/n
times must therefore pair very weakly with every feasible vector
of norm at most two. The actual list of selected indices, not a
nonconstructive averaging choice, supplies this row.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.Rescale

variable {ι : Type*} {m : ℕ} (a : ι → Point m) (order : List ι)

def strict (x : Point m) := ∀ i, 0 < dot (a i) x

def bad (x : Point m) := order.find? fun i => decide (dot (a i) x ≤ 0)

def run : ℕ → Point m × List ι
  | 0 => (0,[])
  | k+1 =>
    let p := run k
    match bad a order p.1 with
    | none => p
    | some i => (a i + p.1,i :: p.2)

variable {a order} {x : Point m} {i : ι}

lemma bad_none (ho : ∀ i, i ∈ order) (h : bad a order x = none) : strict a x := by
  intro i
  exact lt_of_not_ge fun hh => List.find?_eq_none.mp h _ (ho i) (decide_eq_true hh)

lemma bad_some (h : bad a order x = some i) : dot (a i) x ≤ 0 :=
  of_decide_eq_true (List.find?_some (p := fun j => decide (dot (a j) x ≤ 0)) h)

lemma run_size (ha : ∀ i, size (a i) ≤ 4) (order : List ι) (k : ℕ) :
    size (run a order k).1 ≤ 4*k := by
  induction k with
  | zero => simp [run,size,dot]
  | succ k ih =>
    rw [run]
    cases he : bad a order (run a order k).1 with
    | none => simp only [Nat.cast_succ]; linarith
    | some i =>
      dsimp only
      rw [size_add,Nat.cast_succ]
      linarith [bad_some he,ha i]

lemma run_length (a : ι → Point m) (order : List ι) (k : ℕ) :
    (run a order k).2.length ≤ k ∧
    (bad a order (run a order k).1 ≠ none → (run a order k).2.length = k) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run]
    cases he : bad a order (run a order k).1 with
    | none => exact ⟨ih.1.trans (Nat.le_succ _),fun h => (h he).elim⟩
    | some i =>
      have hh := ih.2 (by simp [he])
      simp [hh]

variable [DecidableEq ι]

lemma run_lower (hx : strict a x) (order : List ι) (k : ℕ) (i : ι) :
    ((run a order k).2.count i:ℚ) * dot (a i) x ≤ dot (run a order k).1 x := by
  induction k with
  | zero => simp [run,dot]
  | succ k ih =>
    rw [run]
    cases he : bad a order (run a order k).1 with
    | none => exact ih
    | some j =>
      dsimp only
      rw [dot_add]
      by_cases hj : j = i
      · subst j
        rw [List.count_cons_self,Nat.cast_succ]
        linarith
      rw [List.count_cons_of_ne hj]
      exact ih.trans (le_add_of_nonneg_left (hx j).le)

variable [Fintype ι]

lemma frequent {l : List ι} (ho : ∀ i, i ∈ order)
    (hi : order.argmax (fun j => l.count j) = some i) :
    l.length ≤ Fintype.card ι * l.count i := by
  have hc : ∑ j : ι, l.count j = l.length := by
    simpa only [Multiset.coe_count,Multiset.coe_card] using
      Multiset.sum_count_eq_card (m := (l : Multiset ι)) (s := univ) (fun _ _ => mem_univ _)
  rw [← hc]
  refine (sum_le_sum (g := fun _ => l.count i) (fun j _ => ?_)).trans ?_
  · exact List.le_of_mem_argmax (ho j) hi
  simp

def passes (n K : ℕ) := (32*n*K)^2

lemma thin {K : ℕ} (hK : 0 < K) (ha : ∀ i, size (a i) ≤ 4)
    (ho : ∀ i, i ∈ order) (hx : strict a x) (hb : size x ≤ 4)
    (hf : bad a order (run a order (passes (Fintype.card ι) K)).1 ≠ none)
    (hi : order.argmax (fun j => (run a order (passes (Fintype.card ι) K)).2.count j) = some i) :
    dot (a i) x ≤ 1 / (8*K) := by
  let n := Fintype.card ι
  let T := passes n K
  let l := (run a order T).2
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  have he : T ≤ n * l.count i :=
    ((run_length a order T).2 hf).symm.le.trans (frequent ho hi)
  have he' : (32*(n:ℚ)*K)^2 ≤ (n:ℚ)*l.count i := by
    unfold T passes at he
    exact_mod_cast he
  have hz : size (run a order T).1 ≤ (2*(32*(n:ℚ)*K))^2 := by
    refine (run_size ha order T).trans ?_
    unfold T passes
    push_cast
    exact le_of_eq (by ring)
  have hg : ((l.count i:ℚ) * dot (a i) x) ≤ 2*(32*(n:ℚ)*K) * 2 :=
    (run_lower hx order T i).trans ((le_abs_self _).trans (pairing (by positivity)
      (by norm_num) hz (by norm_num; exact hb)))
  have ht : (32*(n:ℚ)*K)^2 * dot (a i) x ≤ n * (2*(32*(n:ℚ)*K)*2) := by
    refine (mul_le_mul_of_nonneg_right he' (hx i).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 128*n*n*K by positivity)
  linarith only [ht]

#print axioms run_size
#print axioms thin
end KiwiLean.R412.Adaptive.Rescale
