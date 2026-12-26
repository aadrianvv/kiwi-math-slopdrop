import KiwiLean.S0009.WalkRobust

/-! A one-time witness for the divergent test. The gap persists after
deleting an arbitrary prefix whose path remains below the threshold. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def MaxHit (n : ℕ) (u : ℝ) : Set Path :=
  {w | ∃ i ≤ n, ∃ z : ℤ, u ≤ z ∧ Favourite w i z}

def Witness (n : ℕ) (x : ℝ) : Set Path :=
  {w | Ahead w n (x*√n+√n/x) ⌊√n/x⌋₊ ∧ x*√n ≤ position w n ∧
    (position w n:ℝ) ≤ (x+10/x)*√n ∧ ∀ i ≤ n, (position w i:ℝ) ≤ 2*x*√n}

lemma favourite_exists (w : Path) (n : ℕ) : ∃ z, Favourite w n z := by
  have B (z : ℤ) : visits w n z ≤ n+1 := by
    unfold visits
    apply le_trans (Finset.sum_le_card_nsmul (Finset.range (n+1)) _
      1 (fun _ _ => by split <;> norm_num))
    simp
  have f : (range (visits w n)).Finite := (finite_Iic (n+1)).subset
    (by rintro _ ⟨z,rfl⟩; exact B z)
  obtain ⟨k,⟨z,rfl⟩,h⟩ := f.exists_maximal (range_nonempty _)
  exact ⟨z,fun y => le_of_not_gt fun q => q.ne
    ((h (mem_range_self _) q.le).antisymm q.le).symm⟩

lemma maxHit_meas (n : ℕ) (u : ℝ) : MeasurableSet (MaxHit n u) := by
  simp only [MaxHit,Favourite,ofPred_exists,ofPred_and,ofPred_forall]
  exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
    (MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter (MeasurableSet.iInter
      fun y => measurableSet_le (visits_meas i y) (visits_meas i z)))

lemma witness_meas (n : ℕ) (x : ℝ) : MeasurableSet (Witness n x) := by
  have P (i : ℕ) : Measurable (fun w : Path => (position w i:ℝ)) :=
    (measurable_of_countable (fun z : ℤ => (z:ℝ))).comp (position_meas _)
  simp only [Witness,ofPred_and,ofPred_forall]
  exact (ahead_meas n _ _).inter ((measurableSet_le measurable_const (P n)).inter
    ((measurableSet_le (P n) measurable_const).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_le (P i) measurable_const)))

lemma Ahead.restart {w : Path} {m n k : ℕ} {u : ℝ} (h : Ahead w n u k)
    (le : m ≤ n) (old : ∀ i < m, (position w i:ℝ) ≤ u) :
    Ahead (shift w m) (n-m) (u - position w m) k := by
  obtain ⟨z,g⟩ := h
  have high : u < z := by
    by_contra! p
    have := g z p
    omega
  have gap : visits w n z = visits (shift w m) (n-m) (z-position w m) := by
    have e := visits_add w m (n-m) z
    rw [Nat.add_sub_of_le le,Finset.sum_eq_zero,zero_add] at e
    · exact e
    intro i hi
    have v := old i (Finset.mem_range.mp hi)
    exact ite_eq_right (fun q => (v.trans_lt high).ne (by rw [q]))
  refine ⟨z-position w m,fun y hy => ?_⟩
  have K := g (y+position w m) (by rw [Int.cast_add];linarith)
  rw [gap] at K
  have L := (visits_cut w le (y + position w m)).1
  rw [add_sub_cancel_right] at L
  omega

lemma Ahead.hit {w : Path} {n k : ℕ} {u v : ℝ} (h : Ahead w n u k) (p : v ≤ u) :
    w ∈ MaxHit n v := by
  obtain ⟨z,hz⟩ := favourite_exists w n
  exact ⟨n,le_rfl,z,p.trans (h.all hz).le,hz⟩

end KiwiLean.S0009
