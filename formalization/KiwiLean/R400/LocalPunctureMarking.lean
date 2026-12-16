import KiwiLean.R400.LocalPunctureCircle
import KiwiLean.R400.LambdaCuspHomotopy
import KiwiLean.R400.LambdaMarkedTransport
import KiwiLean.R400.FreeLoopMarking

/-!
# R400: the actual local puncture loops give A^m and B^m

The analytic factorization produces the exact positive multiplicity.
We compare only curves inside the disk punctured at zero: interpolate
their continuous logarithms with the same increment to obtain a
free homotopy, not a conclusion from the abelian winding data of
the whole twice-punctured plane. The actual theta cusp has the
standard circular lollipop; simultaneous repetition of a closed
loop homotopy removes its stem for the full positive marked word.
-/

namespace KiwiLean.R400.LocalPunctureMarking

open Complex Set Filter unitInterval
open scoped Topology MatrixGroups
open LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy
open LambdaCuspHomotopy LoopLogIncrement MarkedWordWinding LocalPunctureCircle
open ThetaLambdaCovering LambdaMarkedTransport

noncomputable section

/-- Concatenation of actual loops, with the same parenthesization
as the repository's positive marked word. -/
def repeatLoop {X : Type*} [TopologicalSpace X] {x : X} (p : Path x x) : ℕ → Path x x
  | 0 => Path.refl x
  | n + 1 => p.trans (repeatLoop p n)

theorem repeatLoop_congr_apply {X : Type*} [TopologicalSpace X] {x y : X}
    {p : Path x x} {q : Path y y} (compare : ∀ u, p u = q u) (m : ℕ) (u : I) :
    repeatLoop p m u = repeatLoop q m u := by
  induction m generalizing u with
  | zero =>
    exact p.source.symm.trans ((compare 0).trans q.source)
  | succ n ih =>
    simp only [repeatLoop, Path.trans_apply]
    split_ifs
    · exact compare _
    · exact ih _

private theorem repeatLoop_continuous_family {X T : Type*}
    [TopologicalSpace X] [TopologicalSpace T] {x : T → X}
    (p : ∀ t, Path (x t) (x t))
    (continuous : Continuous (fun su : T × I => p su.1 su.2)) (m : ℕ) :
    Continuous (fun su : T × I => repeatLoop (p su.1) m su.2) := by
  induction m with
  | zero =>
    have read : Continuous (fun su : T × I => p su.1 0) :=
      continuous.comp (continuous_fst.prodMk continuous_const)
    simpa only [(p _).source, repeatLoop, Path.refl_apply] using read
  | succ n ih =>
    exact Path.trans_continuous_family p continuous (fun t => repeatLoop (p t) n) ih

/-- Repeat a free homotopy with its own moving basepoint, rather than
pretending the intermediate paths have a fixed endpoint. -/
def repeat_closed_homotopy {X : Type*} [TopologicalSpace X] {x y : X}
    {p : Path x x} {q : Path y y} (H : ClosedLoopHomotopy p q) (m : ℕ) :
    ClosedLoopHomotopy (repeatLoop p m) (repeatLoop q m) := by
  let moving := squareLoop H.toContinuousMap H.prop
  let S : C(I × I, X) := ⟨fun su => repeatLoop (moving su.1) m su.2,
    repeatLoop_continuous_family moving H.continuous m⟩
  exact closedLoopHomotopyFromSquare S
    (fun u => repeatLoop_congr_apply (fun t => H.apply_zero t) m u)
    (fun u => repeatLoop_congr_apply (fun t => H.apply_one t) m u)
    (fun s => (repeatLoop (moving s) m).source.trans (repeatLoop (moving s) m).target.symm)

private theorem repeatLoop_small {x : PuncturedPlane} {p : Path x x}
    (small : ∀ u, ‖(p u : ℂ)‖ < 1) (m : ℕ) (u : I) : ‖(repeatLoop p m u : ℂ)‖ < 1 := by
  induction m generalizing u with
  | zero => simpa only [repeatLoop, Path.refl_apply, p.source] using small 0
  | succ n ih =>
    simp only [repeatLoop, Path.trans_apply]
    split_ifs
    · exact small _
    · exact ih _

private theorem repeatLoop_zero_one_counts {x : PuncturedPlane} {p : Path x x}
    (once : PuncturedLogCounts p 1 0) (m : ℕ) :
    PuncturedLogCounts (repeatLoop p m) (m : ℤ) 0 := by
  induction m with
  | zero =>
    exact ⟨logIncrement_constant x.2.1, logIncrement_constant (sub_ne_zero.mpr x.2.2.symm)⟩
  | succ n ih =>
    simpa only [repeatLoop, Nat.cast_succ, zero_add, add_comm] using puncturedLogCounts_trans once ih

private theorem exp_turn_is_one (n : ℤ) : Complex.exp (turn n) = 1 := by
  rw [turn, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- Equal zero winding *in the small punctured disk* gives a concrete
free homotopy there: the logarithm stays in the left half-plane by
convexity, and the equal full turns make every intermediate loop close. -/
theorem small_zero_loops_free_of_same_increment {x y : PuncturedPlane}
    {p : Path x x} {q : Path y y} {m : ℤ}
    (pSmall : ∀ u, ‖(p u : ℂ)‖ < 1) (qSmall : ∀ u, ‖(q u : ℂ)‖ < 1)
    (pTurn : HasLogIncrement (fun u => (p u : ℂ)) m)
    (qTurn : HasLogIncrement (fun u => (q u : ℂ)) m) :
    ∃ H : ClosedLoopHomotopy p q, ∀ s u, ‖(H (s, u) : ℂ)‖ < 1 := by
  obtain ⟨L, Lprojects, Lends⟩ := pTurn
  obtain ⟨M, Mprojects, Mends⟩ := qTurn
  let B := fun su : I × I =>
    ((1 - (su.1 : ℝ) : ℝ) : ℂ) * L su.2 + ((su.1 : ℝ) : ℂ) * M su.2
  have left (u : I) : (L u).re < 0 :=
    Real.exp_lt_one_iff.mp (by rw [← Complex.norm_exp, Lprojects]; exact pSmall u)
  have right (u : I) : (M u).re < 0 :=
    Real.exp_lt_one_iff.mp (by rw [← Complex.norm_exp, Mprojects]; exact qSmall u)
  have Bleft (su : I × I) : (B su).re < 0 := by
    let top := max (L su.2).re (M su.2).re
    have neg : top < 0 := max_lt (left su.2) (right su.2)
    have comparedL := mul_le_mul_of_nonneg_left (le_max_left (L su.2).re (M su.2).re)
      (sub_nonneg.mpr su.1.2.2)
    have comparedM := mul_le_mul_of_nonneg_left (le_max_right (L su.2).re (M su.2).re) su.1.2.1
    change (((1 - (su.1 : ℝ) : ℝ) : ℂ) * L su.2 + ((su.1 : ℝ) : ℂ) * M su.2).re < 0
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    dsimp only [top] at neg
    linarith only [comparedL, comparedM, neg]
  have inside (su : I × I) : ‖Complex.exp (B su)‖ < 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr (Bleft su)
  let H : C(I × I, PuncturedPlane) := ⟨fun su =>
    ⟨Complex.exp (B su), Complex.exp_ne_zero _, fun one => (lt_irrefl (1 : ℝ))
      (by simpa only [one, norm_one] using inside su)⟩, ?_⟩
  · have start (u : I) : H (0, u) = p u := by
      apply Subtype.ext
      change Complex.exp (((1 - ((0 : I) : ℝ) : ℝ) : ℂ) * L u +
        (((0 : I) : ℝ) : ℂ) * M u) = (p u : ℂ)
      simpa using Lprojects u
    have finish (u : I) : H (1, u) = q u := by
      apply Subtype.ext
      change Complex.exp (((1 - ((1 : I) : ℝ) : ℝ) : ℂ) * L u +
        (((1 : I) : ℝ) : ℂ) * M u) = (q u : ℂ)
      simpa using Mprojects u
    have closed (s : I) : H (s, 0) = H (s, 1) := by
      apply Subtype.ext
      change Complex.exp (B (s,0)) = Complex.exp (B (s,1))
      have endDiff : B (s,1) = B (s,0) + turn m := by
        simp only [B, Lends, Mends, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      calc
        Complex.exp (B (s, 0)) = Complex.exp (B (s, 0) + turn m) := by
          rw [Complex.exp_add (B (s, 0)) (turn m), exp_turn_is_one, mul_one]
        _ = Complex.exp (B (s, 1)) := congrArg Complex.exp endDiff.symm
    exact ⟨closedLoopHomotopyFromSquare H start finish closed, fun s u => inside (s,u)⟩
  · apply Continuous.subtype_mk
    have Lcontinuous : Continuous (fun su : I × I => L su.2) :=
      L.continuous.comp continuous_snd
    have Mcontinuous : Continuous (fun su : I × I => M su.2) :=
      M.continuous.comp continuous_snd
    unfold B
    fun_prop

/-- A controlled actual cusp gives a standard positive circle free
homotopic to the exact canonical A loop. -/
def standard_free_A (y : ℝ) (hy : 1 ≤ y) (ctl : highControl y (zero_lt_one.trans_le hy)) :
    ClosedLoopHomotopy
      (standardCircle (lambdaMap (heightPoint y (zero_lt_one.trans_le hy)))
        (high_anchor_small y (zero_lt_one.trans_le hy) ctl))
      (loopA y hy) := by
  let hv : 0 < y := zero_lt_one.trans_le hy
  let one := (horocycle_homotopic_standardCircle y hv ctl).some
  let h := (Path.Homotopy.toClosedLoopHomotopy one).symm
  exact h.trans (cuspImageLoop_free_loopA y hy)

private theorem standard_turns (z : PuncturedPlane) (small : ‖(z : ℂ)‖ < 1) :
    PuncturedLogCounts (standardCircle z small) 1 0 := by
  let p := standardCircle z small
  have first : HasLogIncrement (fun u => (p u : ℂ)) 1 := by
    change HasLogIncrement (fun u => (z : ℂ) * positiveTurn u) 1
    simpa only [zero_add] using logIncrement_mul (logIncrement_constant z.2.1) positiveTurn_logIncrement
  let other : C(I, ℂ) := ⟨fun u => 1 - (p u : ℂ),
    continuous_const.sub (continuous_subtype_val.comp p.continuous)⟩
  have closed : other 1 = other 0 :=
    congrArg (fun z : PuncturedPlane => 1 - (z : ℂ)) (p.target.trans p.source.symm)
  have right (u : I) : 0 < (other u).re := by
    change 0 < (1 - (p u : ℂ)).re
    rw [Complex.sub_re, Complex.one_re]
    have magn : ‖(p u : ℂ)‖ = ‖(z : ℂ)‖ := by
      change ‖(z : ℂ) * positiveTurn u‖ = _
      rw [norm_mul, positiveTurn_norm, mul_one]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (magn.symm ▸ small))
  exact ⟨first, logIncrement_zero_of_re_pos other closed right⟩

private theorem repeatLoop_eq_word {letter : Letter} (y : ℝ) (hy : 1 ≤ y) (m : ℕ) :
    repeatLoop (letterLoop y hy letter) m = wordLoop y hy (List.replicate m letter) := by
  induction m with
  | zero => rfl
  | succ n ih => rw [repeatLoop, List.replicate_succ, wordLoop, ih]

theorem local_zero_circle_free_marked_A {f : ℂ → ℂ} {a : ℂ} {m : ℕ} {r : ℝ}
    (D : LocalZeroCircle f a m r) (y : ℝ) (hy : 1 ≤ y)
    (ctl : highControl y (zero_lt_one.trans_le hy)) :
    Nonempty (ClosedLoopHomotopy (wordLoop y hy (List.replicate m Letter.A)) D.actual) := by
  let z := lambdaMap (heightPoint y (zero_lt_one.trans_le hy))
  have small : ‖(z : ℂ)‖ < 1 := high_anchor_small y (zero_lt_one.trans_le hy) ctl
  let circ := standardCircle z small
  have circSmall (u : I) : ‖(circ u : ℂ)‖ < 1 := by
    change ‖(z : ℂ) * positiveTurn u‖ < 1
    rwa [norm_mul, positiveTurn_norm, mul_one]
  have counts := repeatLoop_zero_one_counts (standard_turns z small) m
  obtain ⟨between, _⟩ := small_zero_loops_free_of_same_increment
    D.small_model (repeatLoop_small circSmall m) D.model_zero_turns counts.1
  have repeats : ClosedLoopHomotopy (repeatLoop circ m) (repeatLoop (loopA y hy) m) :=
    repeat_closed_homotopy (standard_free_A y hy ctl) m
  have word : repeatLoop (loopA y hy) m = wordLoop y hy (List.replicate m Letter.A) :=
    repeatLoop_eq_word (letter := Letter.A) y hy m
  rw [word] at repeats
  exact ⟨(D.homotopy.trans (between.trans repeats)).symm⟩

/-- Actual local image circles of a zero are freely marked by the
positive power A^m at the fixed controlled cusp height. -/
theorem analytic_zero_has_marked_A_loop {f : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (analytic : AnalyticAt ℂ f a) (positive : 0 < m)
    (order : analyticOrderAt f a = (m : ℕ∞))
    (y : ℝ) (hy : 1 ≤ y) (ctl : highControl y (zero_lt_one.trans_le hy)) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ r : ℝ, 0 < r → r < eps →
      ∃ (x : PuncturedPlane) (p : Path x x),
        (∀ u, (p u : ℂ) = f (sourceCircle a r u)) ∧
        PuncturedLogCounts p (m : ℤ) 0 ∧
        Nonempty (ClosedLoopHomotopy (wordLoop y hy (List.replicate m Letter.A)) p) := by
  obtain ⟨eps, epsPos, each⟩ := analytic_order_local_zero_circle analytic positive order
  refine ⟨eps, epsPos, ?_⟩
  intro r rp rs
  obtain ⟨D⟩ := each r rp rs
  exact ⟨D.sourceBase, D.actual, D.reads_actual, D.exact_turns, local_zero_circle_free_marked_A D y hy ctl⟩

/-- Value reflection gives the actual B^m local class of a 1-point.
It preserves positive orientation rather than inverting the word. -/
theorem analytic_one_has_marked_B_loop {f : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (analytic : AnalyticAt ℂ f a) (positive : 0 < m)
    (order : analyticOrderAt (fun z => f z - 1) a = (m : ℕ∞))
    (y : ℝ) (hy : 1 ≤ y) (ctl : highControl y (zero_lt_one.trans_le hy)) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ r : ℝ, 0 < r → r < eps →
      ∃ (x : PuncturedPlane) (p : Path x x),
        (∀ u, (p u : ℂ) = f (sourceCircle a r u)) ∧
        PuncturedLogCounts p 0 (m : ℤ) ∧
        Nonempty (ClosedLoopHomotopy (wordLoop y hy (List.replicate m Letter.B)) p) := by
  let F := fun z => 1 - f z
  have Fanalytic : AnalyticAt ℂ F a := analyticAt_const.sub analytic
  have Forder : analyticOrderAt F a = (m : ℕ∞) := by
    have sign : F = -(fun z => f z - 1) := by funext z; dsimp [F]; ring
    rw [sign, analyticOrderAt_neg, order]
  obtain ⟨eps, epsPos, each⟩ := analytic_zero_has_marked_A_loop Fanalytic positive Forder y hy ctl
  refine ⟨eps, epsPos, ?_⟩
  intro r rp rs
  obtain ⟨x, p, reads, counts, ⟨mark⟩⟩ := each r rp rs
  let q := p.map reflectTarget_continuous
  have reflectValues (u : I) : (q u : ℂ) = 1 - (p u : ℂ) := rfl
  have readsF (u : I) : (q u : ℂ) = f (sourceCircle a r u) := by
    rw [reflectValues, reads u]
    change 1 - (1 - f (sourceCircle a r u)) = _
    ring
  have flipped : PuncturedLogCounts q 0 (m : ℤ) :=
    ⟨hasLogIncrement_congr counts.2 fun u => (reflectValues u).symm,
     hasLogIncrement_congr counts.1 fun u => by rw [reflectValues]; ring⟩
  have moved := reflect_word_free_marking y hy (List.replicate m Letter.A) mark
    (γ' := q) (fun _ => rfl)
  have letters : switchWordValues (List.replicate m Letter.A) = List.replicate m Letter.B := by
    simp [switchWordValues, Letter.switchValues]
  rw [letters] at moved
  exact ⟨reflectTarget x, q, readsF, flipped, ⟨moved⟩⟩

private theorem wordSL_replicate (letter : Letter) (m : ℕ) :
    wordSL (List.replicate m letter) = generatorSL letter ^ m := by
  induction m with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, wordSL_cons, ih, pow_succ']

/-- A single individual free marking transports the exact marked
power to its actual lambda lift, at the connector's endpoint. The
connectors for two different punctures need not be the same. -/
theorem lift_endpoint_of_repeated_free_marking {x : PuncturedPlane}
    (p : Path x x) (y : ℝ) (hy : 1 ≤ y) (letter : Letter) (m : ℕ)
    (H : ClosedLoopHomotopy (wordLoop y hy (List.replicate m letter)) p) :
    ∃ β : Path baseTarget x,
      ((β.trans p).trans β.symm).Homotopic (wordLoop y hy (List.replicate m letter)) ∧
      lambdaMap_isCoveringMap.liftPath p (basedConnector β)
        (p.source.trans (basedConnector β).2.symm) 1 =
          generatorSL letter ^ m • (basedConnector β : UpperHalfPlane) := by
  obtain ⟨β, marking⟩ := FreeLoopMarking.exists_connector_of_free_loop_homotopy
    (wordLoop y hy (List.replicate m letter)) p H.toContinuousMap H.apply_zero H.apply_one H.prop
  refine ⟨β, marking, ?_⟩
  rw [← wordSL_replicate letter m]
  exact transported_marked_endpoint β p y hy _ marking

end
end KiwiLean.R400.LocalPunctureMarking
