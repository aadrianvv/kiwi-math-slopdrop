module

public import KiwiLean.P5a.MovingPieces
public import KiwiLean.P5a.DenseScan

/-!
# Linear order of the time intervals for moving targets

Number the pieces consecutively, with `2^j` pieces in each parent.  Within
a parent the crossing times increase with the spatial index.  Between
parents, ordering follows from containment in the parent intervals.
-/

@[expose] public section
namespace KiwiLean.P5a.MovingPieces

/-- Endpoint `e` of the subinterval assigned to label `i`. -/
noncomputable def labelCut (A : ℕ → ℤ) (m j : ℕ) (I J : ℕ → ℕ)
    (U : ℕ → ℕ → ℝ) (i e : ℕ) : ℕ :=
  cut (A (i/2^j)) (2^(m-j)) (2^j) (I (i/2^j)) (J (i/2^j)) (U (i/2^j)) (i%2^j+e)

variable (A : ℕ → ℤ) (m j : ℕ) {I J : ℕ → ℕ} (U : ℕ → ℕ → ℝ)
    {N n : ℕ} {P : ℕ → ℕ → ℝ} {s : ℝ}
    (hIJ : ∀ p < N, I p ≤ J p ∧ J p ≤ n)
    (ho : ∀ p k, p < k → k < N → J p ≤ I k)

theorem labelCut_piece (i : ℕ) :
    Finset.Ico (labelCut A m j I J U i 0) (labelCut A m j I J U i 1) =
      piece (A (i/2^j)) (2^(m-j)) (2^j) (I (i/2^j)) (J (i/2^j)) (U (i/2^j)) (i%2^j) := rfl

include hIJ in
theorem labelCut_bounds {i : ℕ} (hi : i < N*2^j) (e : ℕ) :
    I (i/2^j) ≤ labelCut A m j I J U i e ∧ labelCut A m j I J U i e ≤ J (i/2^j) :=
  cut_bounds _ _ _ (hIJ _ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hi)).1 _ _

include hIJ ho in
theorem labelCut_order {i k : ℕ} (hik : i < k) (hk : k < N*2^j) :
    labelCut A m j I J U i 1 ≤ labelCut A m j I J U k 0 := by
  rcases (show i/2^j ≤ k/2^j from Nat.div_le_div_right hik.le).eq_or_lt with he | hp
  · have hi := Nat.mod_add_div i (2^j)
    have hk' := Nat.mod_add_div k (2^j)
    rw [he] at hi
    unfold labelCut
    rw [he]
    exact cut_mono _ _ _ _ _ _ (by omega)
  · have hk' := (Nat.div_lt_iff_lt_mul (show 0 < 2^j by positivity)).mpr hk
    exact (labelCut_bounds A m j U hIJ (hik.trans hk) 1).2.trans
      ((ho _ _ hp hk').trans (labelCut_bounds A m j U hIJ hk 0).1)

include hIJ ho in
theorem labelCut_valid (hclock : ∀ i < N*2^j, ClockCut.Valid (P i) s) (hs : 0 < s) :
    DenseScan.Valid P s (fun i => labelCut A m j I J U i 0)
      (fun i => labelCut A m j I J U i 1) (N*2^j) n where
  pos := hs
  clock := hclock
  bounds i hi := by
    have hp := (Nat.div_lt_iff_lt_mul (show 0 < 2^j by positivity)).mpr hi
    exact ⟨cut_mono _ _ _ _ _ _ (Nat.le_succ _),
      (labelCut_bounds A m j U hIJ hi 1).2.trans (hIJ _ hp).2⟩
  order i hi := labelCut_order A m j U hIJ ho (Nat.lt_succ_self i) hi

end KiwiLean.P5a.MovingPieces
