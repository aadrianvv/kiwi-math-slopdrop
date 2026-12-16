import KiwiLean.R412.PathCertificate
import KiwiLean.R412.RationalWitness
import Mathlib.Data.Set.Finite.List
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod

/-!
# R412: real-valued feasible data imply rational adaptive acceptance

There are finitely many possible rows with bounded path lengths.
Rationalize the base inequalities together with just those path
inequalities valid at the real witness. The list of rows used here
need not be computed or passed to the linear oracle.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Adaptive

variable {m n N : ℕ} {ι S : Type*}

theorem evaluate_row (i : Fin m) (x : Fin m → ℝ) (p : List (Fin m)) :
    evaluate (row i p) x = x i - cost x p := by
  have he (j : Fin m) : evaluate (unit j) x = x j := by simp [evaluate,unit,apply_ite Rat.cast]
  induction p with
  | nil => simp [row,he,cost]
  | cons j p ih =>
    have h : evaluate (row i (j :: p)) x = evaluate (row i p) x - evaluate (unit j) x := by
      simp only [evaluate,row,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
    rw [h,ih,he]
    simp only [cost,List.map_cons,List.sum_cons]
    ring

theorem rational_paths [Finite ι] (a : ι → Point m) (r : ι → ℚ) (x : Fin m → ℝ)
    (hx : ∀ i, evaluate (a i) x ≤ r i) (A : ℕ) :
    ∃ w : Point m, (∀ i, dot (a i) w ≤ r i) ∧
      ∀ i p, List.length p ≤ A → x i ≤ cost x p → w i ≤ cost w p := by
  classical
  let L := {l : List (Fin m) | l.length ≤ A}
  let : Finite L := List.finite_length_le _ _
  let C := {u : Fin m × ↥L // x u.1 ≤ cost x u.2.val}
  let B : ι ⊕ C → Point m := Sum.elim a fun u => row u.val.1 u.val.2.val
  let d : ι ⊕ C → ℚ := Sum.elim r fun _ => 0
  have h : ∀ i, evaluate (B i) x ≤ d i := by
    rintro (i|u)
    · exact hx i
    · simpa only [B,d,Sum.elim_inr,evaluate_row,Rat.cast_zero,sub_nonpos] using
        (show x u.val.1 ≤ cost x u.val.2.val from u.property)
  obtain ⟨w,hw⟩ := rational_feasible B d x h
  refine ⟨w,fun i => hw (.inl i),fun i p hp he => ?_⟩
  have hu := hw (.inr ⟨(i,⟨p,hp⟩),he⟩)
  simpa only [B,d,Sum.elim_inr,dot_row,sub_nonpos] using hu

variable {P : Point m → Prop} {lp : Point m → Point m}
  {test : S → Point m → Option (Point m × S)} {y : Point m}

/-- Every returned row comes from selected paths witnessing an actual
violation. Acceptance can use an arbitrary family of realized lists. -/
def PathTests (P : Point m → Prop) (test : S → Point m → Option (Point m × S))
    (N n : ℕ) (x : Fin m → ℝ) :=
  ∀ s y a t, P y → test s y = some (a,t) →
    ∃ i, ∃ p : List (List (Fin m)), a = row i p.flatten ∧ p.length ≤ N+1 ∧
      (∀ l ∈ p, l.length ≤ n) ∧ cost y p.flatten + 1/8 < y i ∧ x i ≤ cost x p.flatten

theorem path_search [Finite ι] (a : ι → Point m) (r : ι → ℚ)
    (base : ∀ w, (∀ i, dot (a i) w ≤ r i) → P w)
    (x : Fin m → ℝ) (hx : ∀ i, evaluate (a i) x ≤ r i)
    (H : LinearOracle P lp) (hm : 0 < m) (ht : PathTests P test N n x) (s : S) (hy : P y) :
    ∃ s' y', search lp test (cutBound N n) (outer m (cutBound N n)) s y = some (s',y') ∧
      P y' ∧ test s' y' = none := by
  obtain ⟨w,hb,hw⟩ := rational_paths a r x hx ((N+1)*n)
  refine adaptive_success H hm (by unfold cutBound; omega) (base w hb) ?_ s hy
  intro u z c t hp h
  obtain ⟨i,p,rfl,hl,hh,hz,he⟩ := ht _ _ _ _ hp h
  exact path_failure hl hh hz (hw i _ ((flatten_bound p hh).trans (Nat.mul_le_mul_right _ hl)) he)

end KiwiLean.R412.Adaptive
