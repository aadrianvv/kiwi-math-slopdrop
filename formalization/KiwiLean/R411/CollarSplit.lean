import KiwiLean.R411.CollarPolynomial

/-! # Splitting an alternating contact sequence at the junction

Each contact before the cut starts an interval containing a root.
If the last sign persists up to b, use b as an additional sample on
the right instead. This accounts for a possible zero at b as well.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set

variable {F y : ℝ → ℝ} {Y : ℕ → ℝ} {n m q : ℕ} {b L : ℝ}

structure Locations (n m q : ℕ) (b L : ℝ) (Y : ℕ → ℝ) : Prop where
  bound : q < n
  mem : ∀ i < n+m, Y i ∈ Icc 0 L
  ordered : ∀ i < n+m, ∀ j < n+m, i < j → Y i < Y j
  before : ∀ i < q, Y i < b
  after : b ≤ Y q
  spacing : ∀ i < q, grid ((i:ℝ)/n) ≤ Y i

theorem Locations.right (hl : Locations n m q b L Y)
    (hs : ∀ i < n+m, 0 < (-1:ℝ)^i * F (Y i)) :
    Signs F b L ((-1:ℝ)^q) (n-q+m) := by
  have hq := hl.bound
  refine ⟨fun i => Y (q+i),?_,?_,?_⟩
  · intro i hi
    have hu : q+i < n+m := by omega
    refine ⟨hl.after.trans ?_,(hl.mem _ hu).2⟩
    by_cases h : i = 0
    · simp [h]
    exact (hl.ordered _ (by omega) _ hu (by omega)).le
  · intro i hi
    exact hl.ordered _ (by omega) _ (by omega) (by omega)
  · intro i hi
    rw [←pow_add]
    exact hs _ (by omega)

theorem Locations.right_extra (hl : Locations n m (q+1) b L Y)
    (hs : ∀ i < n+m, 0 < (-1:ℝ)^i * F (Y i)) (hp : 0 < (-1:ℝ)^q * F b) :
    Signs F b L ((-1:ℝ)^q) (n-q+m) := by
  have hq := hl.bound
  have hh : b < Y (q+1) := by
    refine lt_of_le_of_ne hl.after ?_
    intro he
    have ht := hs (q+1) (by omega)
    rw [←he,pow_succ] at ht
    linarith
  refine ⟨fun i => if i = 0 then b else Y (q+i),?_,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · exact ⟨le_rfl,hh.le.trans (hl.mem _ (by omega)).2⟩
    · have hu : q+i < n+m := by omega
      refine ⟨hh.le.trans ?_,(hl.mem _ hu).2⟩
      rcases eq_or_ne i 1 with h|h
      · simp [h]
      exact (hl.ordered _ (by omega) _ hu (by omega)).le
  · intro i hi
    simp only [Nat.succ_ne_zero,ite_false]
    split
    · subst i; exact hh
    · exact hl.ordered _ (by omega) _ (by omega) (by omega)
  · intro i hi
    dsimp only
    split
    · subst i; simpa
    · rw [←pow_add]
      exact hs _ (by omega)

theorem Locations.roots (hl : Locations n m q b L Y)
    (hf : Continuous F) (hs : ∀ i < n+m, 0 < (-1:ℝ)^i * F (Y i))
    {r : ℕ} (hr : r ≤ q) (hb : r = q → 0 < r → 0 ≤ (-1:ℝ)^r * F b) :
    ∃ z : ℕ → ℝ, Capped n b r z ∧
      (∀ i < r, ∀ j < r, i < j → z i < z j) ∧ (∀ i < r, z i ∈ Icc 0 b) ∧
      (∀ i < r, F (z i) = 0) := by
  have hq := hl.bound
  have he (i : ℕ) : ∃ t, i < r →
      Y i < t ∧ t ≤ b ∧ (i+1 < q → t ≤ Y (i+1)) ∧ F t = 0 := by
    by_cases hi : i < r
    · let u := if i+1 < q then Y (i+1) else b
      have hu : Y i < u ∧ u ≤ b ∧ (-1:ℝ)^i * F u ≤ 0 := by
        unfold u
        split
        · have hh := hs (i+1) (by omega)
          rw [pow_succ] at hh
          exact ⟨hl.ordered _ (by omega) _ (by omega) (by omega),
            (hl.before _ (by omega)).le,by linarith only [hh]⟩
        · have hh := hb (by omega) (by omega)
          rw [show r = i+1 by omega,pow_succ] at hh
          exact ⟨hl.before _ (by omega),le_rfl,by linarith only [hh]⟩
      have hh := hs i (by omega)
      have hc : Continuous (fun t => (-1:ℝ)^i * F t) := continuous_const.mul hf
      obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' hu.1.le hc.continuousOn ⟨hu.2.2,hh.le⟩
      have ht'' : Y i < t := lt_of_le_of_ne ht.1 (by intro h; rw [h] at hh; exact hh.ne' ht')
      exact ⟨t,fun _ => ⟨ht'',ht.2.trans hu.2.1,fun h => ht.2.trans_eq (ite_eq_left h),
        (mul_eq_zero.mp ht').resolve_left (by simp)⟩⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose z hz using he
  refine ⟨z,⟨by omega,fun i hi => (min_le_right _ _).trans
    ((hl.spacing _ (by omega)).trans (hz i hi).1.le)⟩,?_,?_,fun i hi => (hz i hi).2.2.2⟩
  · intro i hi j hj hij
    refine lt_of_le_of_lt ((hz i hi).2.2.1 (by omega)) (lt_of_le_of_lt ?_ (hz j hj).1)
    rcases eq_or_ne (i+1) j with h|h
    · rw [h]
    exact (hl.ordered _ (by omega) _ (by omega) (by omega)).le
  · intro i hi
    exact ⟨(hl.mem i (by omega)).1.trans (hz i hi).1.le,(hz i hi).2.1⟩

theorem Locations.initial (hl : Locations n m q b L Y)
    (hf : ContDiff ℝ (n-1:ℕ) F)
    (ht : ∀ t ∈ Icc 0 b, iteratedDeriv (n-1) F t = iteratedDeriv (n-1) F b)
    (hno : ¬ Slopes (iteratedDeriv (n-1) F) b L (-((-1:ℝ)^n)) (m+1))
    (hs : ∀ i < n+m, 0 < (-1:ℝ)^i * F (Y i)) : InitialCone n b F := by
  have hq := hl.bound
  by_cases hb : 0 < q ∧ (-1:ℝ)^q * F b < 0
  · cases q with
    | zero => omega
    | succ q =>
      have hp : 0 < (-1:ℝ)^q * F b := by rw [pow_succ] at hb; linarith [hb.2]
      obtain ⟨z,hc,ho,hm,hz⟩ := hl.roots hf.continuous hs (Nat.le_succ q) (by omega)
      exact initial_of_run (by omega) hf ht hno (hl.right_extra hs hp) (by omega) z hc ho hm hz
  obtain ⟨z,hc,ho,hm,hz⟩ := hl.roots hf.continuous hs le_rfl
    (fun _ h => le_of_not_gt fun h' => hb ⟨h,h'⟩)
  exact initial_of_run (by omega) hf ht hno (hl.right hs) hq z hc ho hm hz

#print axioms Locations.initial
end KiwiLean.R411.Collar
