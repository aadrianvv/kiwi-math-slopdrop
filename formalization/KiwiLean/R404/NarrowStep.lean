import KiwiLean.R404.FiniteRSWEquivalence
import KiwiLean.R404.TriangularRectPivotalPaths

/-! # A single fixed lower bound for the minority colour suffices

Rectangular Hex duality turns the estimate near probability one into
an easy-to-hard crossing estimate for the opposite colour. Nolin's
finite-size bound supplies a fixed lower bound on easy crossings up to
a fixed fraction of the original scale. Chaining at that smaller scale
then recovers the required width at the original scale.
-/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock

open Set MeasureTheory Aspect KiwiLean.R398.Arm

/-- In the strict inner rectangle a failed crossing is exactly a
transverse crossing of the other colour, in probability. -/
theorem coreProb_complement (p : Bias) {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h) :
    coreProb p w h + coreProb (unitInterval.symm p) h w = 1 := by
  refine le_antisymm (le_sub_iff_add_le.mp (crossing_reverse p (by omega : 2 ≤ w) hh)) ?_
  let A := horizontalRect 0 0 (w - 2) (h - 2)
  let B := horizontalRect 0 0 (h - 2) (w - 2)
  have cover : A ∪ reverseAxes ⁻¹' B = univ := by
    apply Set.eq_univ_of_forall
    intro ω
    rcases hex_rectangle_crossing_dichotomy (w - 2) (h - 2) (by omega) (by omega) ω with
      H | ⟨b,t,hb,ht,P⟩
    · exact Or.inl H
    refine Or.inr ⟨orientSite true false b, orientSite true false t, hb, ht,
      P.orient_of_mapsTo true false ?_⟩
    rintro z ⟨color,hx,hy⟩
    refine ⟨?_,hy,hx⟩
    change (!ω (orientSite true false (orientSite true false z))) = true
    rw [orientSite_involutive]
    exact color
  have measurable : MeasurableSet B :=
    (local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  have both := measureReal_union_le (μ := siteLaw p) A (reverseAxes ⁻¹' B)
  rw [cover, probReal_univ,
    (reverseAxes_preserves p).measureReal_preimage measurable.nullMeasurableSet] at both
  have shift (b : Bias) {j k : ℕ} (hj : 3 ≤ j) (hk : 3 ≤ k) :
      (siteLaw b).real (horizontalRect 0 0 (j - 2) (k - 2)) ≤ coreProb b j k := by
    have pad := core_padded 1 1 (j - 2) (k - 2)
    rw [sub_self, Nat.sub_add_cancel (by omega : 2 ≤ j),
      Nat.sub_add_cancel (by omega : 2 ≤ k)] at pad
    rw [coreProb, pad]
    exact RectPivotal.move_horizontal b _ _ _ _
  exact both.trans (add_le_add (shift p hw hh) (shift _ hh hw))

/-- The single remaining geometric estimate. Here `prob p j` is the
easy crossing of the j by 20j rectangle, with uncoloured end sides. -/
def FixedMinorityStep : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∃ N : ℕ, ∀ (p : Bias), p ≤ critical → ∀ n : ℕ, N ≤ n → 17 ≤ n →
    (∀ j : ℕ, 2 ≤ j → j ≤ n → Real.exp (-1) / 14400 ≤ prob p j) →
    q ≤ coreProb p (increment n) n

/-- A positive easy crossing at size n rules out a rare easy crossing
at any size j up to n/(2k), for k chosen from the input probability. -/
theorem easy_window (p : Bias) {δ : ℝ} {k n : ℕ} (hk : 0 < k)
    (small : Real.exp 1 * Real.exp (-(k : ℝ)) < δ) (hn : 17 ≤ n)
    (easy : δ ≤ coreProb p n (increment n)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n / (2*k) → Real.exp (-1) / 14400 ≤ prob p j := by
  have tall : δ ≤ (siteLaw p).real (relaxedHorizontal 0 0 n (20*n)) := by
    rw [← coreProb_eq p (by omega : 2 ≤ n)]
    exact easy.trans (measureReal_mono (core_subslab (by omega) le_rfl le_rfl
      (by unfold increment; omega)))
  intro j hj bound
  by_contra! low
  have rare : 14400 * prob p j ≤ Real.exp (-1) := by linarith only [low]
  have upper := tall.trans (finite_size_exponential p hj rare (by omega))
  have ratio : (k : ℝ) ≤ 1/2 * ((n : ℝ) / (j : ℝ)) := by
    have jp : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have rel := (Nat.le_div_iff_mul_le (by omega : 0 < 2*k)).mp bound
    have realRel : (j : ℝ) * (2*(k : ℝ)) ≤ n := by exact_mod_cast rel
    rw [← mul_div_assoc, le_div_iff₀ jp]
    nlinarith only [realRel]
  exact small.not_ge (upper.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg ratio)) (Real.exp_pos _).le))

/-- Use a seed of any height at least three. Each additional copy
extends the width by the excess of the seed width over its height. -/
theorem chain_to_increment (p : Bias) {m n d j : ℕ} (hm3 : 3 ≤ m) (mn : m ≤ n)
    (span : increment n ≤ m + (j + 1)*d) {q : ℝ} (hq : 0 ≤ q)
    (seed : q ≤ coreProb p (m + d) m) :
    q ^ (2*j + 1) ≤ coreProb p (increment n) n := by
  let D := fun p w h => if 3 ≤ h then coreProb p w h else 0
  have G : Gluing D := by
    constructor
    · intro b h w v _ hw hv
      by_cases hh : 3 ≤ h
      · simpa only [D, ite_eq_left hh, coreProb] using core_inner_gluing.cut b h w v hh hw hv
      · simp [D, hh]
    · intro b h w v _ hw hv
      by_cases hh : 3 ≤ h
      · simpa only [D, ite_eq_left hh, coreProb] using core_inner_gluing.join b h w v hh hw hv
      · simp [D, hh]
  have s : q ≤ D p (m + d) m := by
    simpa only [D, ite_eq_left hm3] using seed
  have glued : q ^ (2*(j) + 1) ≤ coreProb p (m + (j + 1)*d) m := by
    simpa only [D, ite_eq_left hm3] using chain G p (by omega) hq s (j)
  have crop : core 0 0 (m + (j + 1)*d) m ⊆ core 0 0 (increment n) n :=
    core_subslab (by unfold increment; omega) le_rfl (by omega) mn
  exact glued.trans (measureReal_mono crop)

private theorem chain_to_original (p : Bias) {k n : ℕ} (hk : 0 < k)
    (hm : 17 ≤ n / (2*k)) {q : ℝ} (hq : 0 ≤ q)
    (seed : q ≤ coreProb p (increment (n / (2*k))) (n / (2*k))) :
    q ^ (2*(360*k) + 1) ≤ coreProb p (increment n) n := by
  let m := n / (2*k)
  let d := (m - 2) / 15
  have hm3 : 3 ≤ m := by omega
  have mn : m ≤ n := Nat.div_le_self _ _
  have cover : m + 1 ≤ 90*d := by unfold d; omega
  have span : increment n ≤ m + (360*k + 1)*d := by
    calc
      _ ≤ 2*n := by unfold increment; omega
      _ ≤ 2*(2*k*(m + 1)) := Nat.mul_le_mul_left 2 (Nat.lt_mul_div_succ n (by omega)).le
      _ ≤ 2*(2*k*(90*d)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ cover)
      _ = 360*k*d := by ring
      _ ≤ _ := by rw [Nat.add_mul, one_mul]; omega
  exact chain_to_increment p hm3 mn span hq seed

/-- One fixed threshold suffices for every positive input probability.
The number of rectangles depends only on that input. -/
theorem FixedMinorityStep.easy_to_hard (S : FixedMinorityStep) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℕ, ∀ (p : Bias), p ≤ critical → ∀ n : ℕ, M ≤ n → 17 ≤ n →
      δ ≤ coreProb p n (increment n) → r ≤ coreProb p (increment n) n := by
  obtain ⟨q,hq,N,step⟩ := S
  obtain ⟨k,big⟩ := exists_nat_gt (max 0 (1 - Real.log δ))
  have hk : 0 < k := by exact_mod_cast (max_lt_iff.mp big).1
  have small : Real.exp 1 * Real.exp (-(k : ℝ)) < δ := by
    rw [← Real.exp_add]
    refine (Real.exp_lt_exp.mpr ?_).trans_eq (Real.exp_log hd)
    linarith only [(max_lt_iff.mp big).2]
  refine ⟨q ^ (2*(360*k) + 1), pow_pos hq _, max N 17 * (2*k), ?_⟩
  intro p hp n large hn easy
  have m := (Nat.le_div_iff_mul_le (by omega : 0 < 2*k)).mpr large
  obtain ⟨mn,mh⟩ := max_le_iff.mp m
  exact chain_to_original p hk mh hq.le
    (step p hp _ mn mh (easy_window p hk small hn easy))

/-- For the positive tail we may lower a majority bias to the critical
bias. For the tail at one we apply the same bound to the other colour. -/
theorem FixedMinorityStep.narrow (S : FixedMinorityStep) : NarrowTail := by
  constructor
  · intro δ hd _
    obtain ⟨r,hr,M,step⟩ := S.easy_to_hard (lt_min hd (by norm_num : (0 : ℝ) < 1/2))
    refine ⟨r,hr,M,?_⟩
    intro p n large hn sq
    have easy (b : Bias) : coreProb b n n ≤ coreProb b n (increment n) :=
      measureReal_mono (core_subslab (by omega) le_rfl le_rfl (by unfold increment; omega))
    rcases le_total p critical with hp | hp
    · exact step p hp n large hn ((min_le_left _ _).trans (sq.trans (easy p)))
    have half : 1/2 ≤ coreProb critical n n := critical_square (by omega)
    exact (step critical le_rfl n large hn
      ((min_le_right _ _).trans (half.trans (easy critical)))).trans (monotone_core hp _ _ _ _)
  · intro δ hd
    obtain ⟨r,hr,M,step⟩ := S.easy_to_hard hd
    let e := min (r / 2) (1 / 4)
    have er : e < r := (min_le_left _ _).trans_lt (by linarith only [hr])
    have eh : e < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨e,lt_min (half_pos hr) (by norm_num),eh,M,?_⟩
    intro p n large hn sq
    have hn3 : 3 ≤ n := by omega
    have hi : n ≤ increment n := by unfold increment; omega
    have small : coreProb (unitInterval.symm p) n n ≤ e := by
      linarith only [coreProb_complement p hn3 hn3, sq]
    have minority : unitInterval.symm p ≤ critical := by
      by_contra! h
      have half : 1/2 ≤ coreProb (unitInterval.symm p) n n :=
        (critical_square (by omega : 2 ≤ n)).trans (monotone_core h.le _ _ _ _)
      exact eh.not_ge (half.trans small)
    have fail : coreProb (unitInterval.symm p) n (increment n) < δ := by
      apply lt_of_not_ge
      intro easy
      have hard := step _ minority n large hn easy
      exact er.not_ge ((hard.trans (core_inner_gluing.cut _ n n _ hn3 le_rfl hi)).trans small)
    linarith only [coreProb_complement p (hn3.trans hi) hn3, fail]

/-- This geometric step is equivalent to both finite RSW estimates
together. The threshold is independent of every requested accuracy. -/
theorem fixed_minority_step_iff_finite_rsw : FixedMinorityStep ↔ FiniteBernoulliRSW := by
  refine ⟨fun S => finite_rsw_of_narrow S.narrow, fun H => ?_⟩
  let t := Real.exp (-1) / 14400
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨e,he,eh,high⟩ := H.at_one 20 (by decide) (t / 2) (half_pos ht)
  obtain ⟨q,hq,low⟩ := H.positive 2 le_rfl e he (by linarith only [eh])
  refine ⟨q,hq,17,?_⟩
  intro p _ n _ hn window
  have np : 2 ≤ n := by omega
  have sq : e ≤ coreProb p n n := by
    by_contra! small
    have near : 1-e ≤ coreProb (unitInterval.symm p) n n := by
      linarith only [coreProb_complement p (by omega : 3 ≤ n) (by omega : 3 ≤ n), small]
    rw [coreProb_eq _ np] at near
    have hard := high (unitInterval.symm p) n np near
    rw [← coreProb_eq _ (by omega : 2 ≤ 20*n)] at hard
    have easy : t ≤ coreProb p n (20*n) := window n np le_rfl
    linarith only [coreProb_complement p (by omega : 3 ≤ n) (by omega : 3 ≤ 20*n),
      easy, hard, ht]
  rw [coreProb_eq _ np] at sq
  have hard := low p n np sq
  rw [← coreProb_eq _ (by omega : 2 ≤ 2*n)] at hard
  exact hard.trans (core_inner_gluing.cut p n (increment n) (2*n) (by omega)
    (by unfold increment; omega) (by unfold increment; omega))

#print axioms coreProb_complement
#print axioms easy_window
#print axioms FixedMinorityStep.easy_to_hard
#print axioms FixedMinorityStep.narrow
#print axioms fixed_minority_step_iff_finite_rsw

end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
