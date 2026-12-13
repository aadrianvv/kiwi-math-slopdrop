import KiwiLean.P5e.NodeClock
import KiwiLean.P5e.SmallBranching

/-! A base-N time address is also a lineage of the normalized tree.
Use a terminal address for each closed cell individually; shared
endpoints are allowed, with no arbitrary reassignment. -/
namespace KiwiLean.P5e.Pieces.Calendar
open KiwiLean.P5d Finset Branching
noncomputable section

variable {N n i j : ℕ} {u : ℕ → Fin N}

def trail (u : ℕ → Fin N) : ℕ → List (Fin N)
  | 0 => []
  | n+1 => trail u n ++ [u n]

def code (p : List (Fin N)) : ℕ :=
  p.foldl (fun k a ↦ N*k+a.val) 0

def time (p : List (Fin N)) (t : ↥unitInterval) : ℝ :=
  p.foldl (fun y a ↦ (N:ℝ)*y-a.val) (t:ℝ)

@[simp] theorem trail_length (u : ℕ → Fin N) (n : ℕ) : (trail u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [trail,ih]

theorem time_trail (u : ℕ → Fin N) (t : ↥unitInterval) (n : ℕ) :
    time (trail u n) t = lineageClock u t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lineageClock,← ih,trail,time,List.foldl_append]
    rfl

theorem code_extend (p : List (Fin N)) (a : Fin N) :
    code (p ++ [a]) = N*code p + a.val := by rw [code,List.foldl_append]; rfl

theorem clock_code (u : ℕ → Fin N) (t : ↥unitInterval) (n : ℕ) :
    lineageClock u t n = ((N^n:ℕ):ℝ)*(t:ℝ) - (code (trail u n):ℝ) := by
  induction n with
  | zero => simp [lineageClock,trail,code]
  | succ n ih =>
    rw [lineageClock,ih,trail,code_extend,pow_succ']
    push_cast
    ring

theorem trail_congr {u v : ℕ → Fin N} (h : ∀ j < n, u j = v j) :
    trail u n = trail v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trail,trail,ih (fun j hj ↦ h j (by omega)),h n (by omega)]

theorem address (hn : 0 < N) (hi : i < N^n) : ∃ u : ℕ → Fin N, code (trail u n) = i := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero] at hi
    exact ⟨fun _ ↦ ⟨0,hn⟩,(Nat.eq_zero_of_le_zero (by omega : i ≤ 0)).symm⟩
  | succ n ih =>
    rw [pow_succ] at hi
    obtain ⟨u,hu⟩ := ih ((Nat.div_lt_iff_lt_mul hn).mpr hi)
    let v := fun j ↦ if j = n then (⟨i%N,Nat.mod_lt _ hn⟩ : Fin N) else u j
    have hv : trail v n = trail u n := trail_congr (fun j hj ↦ ite_eq_right hj.ne)
    refine ⟨v,?_⟩
    rw [trail,code_extend,hv,hu,show (v n).val = i%N by simp [v]]
    exact Nat.div_add_mod i N

theorem address_cell (hn : 0 < N) (hi : i < N^n) {t : ↥unitInterval}
    (ht : t ∈ KiwiLean.P5d.cell (N^n) i) :
    ∃ u : ℕ → Fin N, code (trail u n) = i ∧ lineageClock u t n ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨u,hu⟩ := address hn hi
  refine ⟨u,hu,?_⟩
  rw [clock_code,hu]
  exact ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2]⟩

#print axioms address_cell
end
end KiwiLean.P5e.Pieces.Calendar