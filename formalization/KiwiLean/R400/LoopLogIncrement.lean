import KiwiLean.R400.WordFreeMarkingTransport
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Integer winding as the exact increment of a continuous logarithm

The increment is independent of the lift and invariant under actual
free homotopies of closed nonzero loops. These are covering-map
statements for the genuine complex exponential; no winding formula
for a holomorphic function is assumed.
-/

set_option autoImplicit false

namespace KiwiLean.R400.LoopLogIncrement

open Set Function unitInterval
open scoped Topology
open LambdaCompactReduction LambdaMarkedLoops

noncomputable section

abbrev NonzeroPlane := {z : ℂ // z ≠ 0}

private def exponential (z : ℂ) : NonzeroPlane := ⟨Complex.exp z, Complex.exp_ne_zero z⟩

private theorem exponential_isCovering : IsCoveringMap exponential :=
  Complex.isCoveringMap_exp

/-- One positive full vertical turn. -/
def turn (n : ℤ) : ℂ := (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

theorem turn_injective : Function.Injective turn := by
  intro n m equality
  have nonzero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have coerced : (n : ℂ) = (m : ℂ) := mul_right_cancel₀ nonzero equality
  exact_mod_cast coerced

@[simp] theorem turn_zero : turn 0 = 0 := by simp [turn]
theorem turn_add (m n : ℤ) : turn (m + n) = turn m + turn n := by simp [turn, add_mul]
theorem turn_neg (n : ℤ) : turn (-n) = -turn n := by simp [turn]
theorem turn_mul (m n : ℤ) : turn (m * n) = (m : ℂ) * turn n := by simp [turn, mul_assoc]

/-- The exact finite increment of a continuous logarithmic path.
Path operations will use this same predicate on their actual curves. -/
def HasLogIncrement (curve : I → ℂ) (n : ℤ) : Prop :=
  ∃ logLift : C(I, ℂ),
    (∀ u, Complex.exp (logLift u) = curve u) ∧ logLift 1 = logLift 0 + turn n

/-- A lift with no derivative/analytic assumption, produced by the
actual exponential covering on any simply connected source. -/
theorem exists_continuous_log_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, NonzeroPlane)) (start : A) :
    ∃ L : C(A, ℂ), ∀ x, Complex.exp (L x) = (f x : ℂ) := by
  let z := Complex.log (f start : ℂ)
  have over : exponential z = f start := Subtype.ext (Complex.exp_log (f start).2)
  obtain ⟨L, ⟨_, lifts⟩, _⟩ :=
    exponential_isCovering.existsUnique_continuousMap_lifts f start z over
  exact ⟨L, fun x => congrArg Subtype.val (congrFun lifts x)⟩

/-- Two continuous logarithms of the same function on a connected
domain differ by their difference at one point. -/
theorem log_lifts_differ_by_constant {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → ℂ} (fCont : Continuous f) (gCont : Continuous g)
    (same : ∀ x, Complex.exp (f x) = Complex.exp (g x)) (base : A) :
    ∀ x, f x = g x + (f base - g base) := by
  let diff := f base - g base
  have expDiff : Complex.exp diff = 1 := by
    dsimp only [diff]
    rw [Complex.exp_sub, same base, div_self (Complex.exp_ne_zero _)]
  have sameProjection : exponential ∘ f = exponential ∘ fun x => g x + diff := by
    funext x
    apply Subtype.ext
    change Complex.exp (f x) = Complex.exp (g x + diff)
    rw [Complex.exp_add, expDiff, mul_one, same x]
  have equal := exponential_isCovering.eq_of_comp_eq fCont (gCont.add continuous_const)
    sameProjection base (by dsimp [diff]; ring)
  exact fun x => congrFun equal x

theorem hasLogIncrement_congr {f g : I → ℂ} {n : ℤ}
    (has : HasLogIncrement f n) (eq : ∀ u, f u = g u) : HasLogIncrement g n := by
  obtain ⟨L, projects, ends⟩ := has
  exact ⟨L, fun u => (projects u).trans (eq u), ends⟩

theorem hasLogIncrement_unique {curve : I → ℂ} {m n : ℤ}
    (first : HasLogIncrement curve m) (second : HasLogIncrement curve n) : m = n := by
  obtain ⟨L, projL, endL⟩ := first
  obtain ⟨R, projR, endR⟩ := second
  have compare := log_lifts_differ_by_constant L.continuous R.continuous
    (fun u => (projL u).trans (projR u).symm) 0 1
  apply turn_injective
  linear_combination compare - endL + endR

/-- The lift of every closed nonzero curve has an integral increment. -/
theorem exists_logIncrement (curve : C(I, NonzeroPlane)) (closed : curve 0 = curve 1) :
    ∃ n : ℤ, HasLogIncrement (fun u => (curve u : ℂ)) n := by
  let _ : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let _ : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L, projects⟩ := exists_continuous_log_lift curve 0
  have endsEqual : Complex.exp (L 1) = Complex.exp (L 0) :=
    (projects 1).trans ((congrArg Subtype.val closed.symm).trans (projects 0).symm)
  obtain ⟨n, turnEq⟩ := Complex.exp_eq_exp_iff_exists_int.mp endsEqual
  exact ⟨n, L, projects, turnEq⟩

/-- A genuine free homotopy preserves the increment. Lift the square,
compare the two vertical edges that have the same projection, and
read the terminal horizontal lift. -/
theorem logIncrement_of_closed_homotopy {x y : NonzeroPlane} {p : Path x x} {q : Path y y}
    (H : ClosedLoopHomotopy p q) {n : ℤ} (count : HasLogIncrement (fun u => (p u : ℂ)) n) :
    HasLogIncrement (fun u => (q u : ℂ)) n := by
  let _ : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let _ : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L, projects⟩ := exists_continuous_log_lift H.toContinuousMap (0, 0)
  obtain ⟨startLog, startProjects, startIncrement⟩ := count
  have firstProjection (u : I) : Complex.exp (L (0, u)) = Complex.exp (startLog u) := by
    rw [projects, startProjects]
    exact congrArg Subtype.val (H.apply_zero u)
  have bottomCont : Continuous (fun u : I => L (0, u)) :=
    L.continuous.comp (continuous_const.prodMk continuous_id)
  have bottomCompare := log_lifts_differ_by_constant bottomCont startLog.continuous firstProjection 0 1
  have bottomIncrement : L (0, 1) = L (0, 0) + turn n := by
    linear_combination bottomCompare + startIncrement
  have sideProjects (s : I) : Complex.exp (L (s, 1)) = Complex.exp (L (s, 0)) := by
    rw [projects, projects]
    exact congrArg Subtype.val (H.prop s).symm
  have leftCont : Continuous (fun s : I => L (s, 0)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have rightCont : Continuous (fun s : I => L (s, 1)) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have sideCompare := log_lifts_differ_by_constant rightCont leftCont sideProjects 0 1
  let topLog : C(I, ℂ) := ⟨fun u => L (1, u), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨topLog, fun u => ?_, ?_⟩
  · exact (projects (1, u)).trans (congrArg Subtype.val (H.apply_one u))
  · change L (1, 1) = L (1, 0) + turn n
    linear_combination sideCompare + bottomIncrement

/-- Postcompose the actual free homotopy with a continuous map. -/
def map_closed_loop_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y : X} {p : Path x x} {q : Path y y}
    (H : ClosedLoopHomotopy p q) (f : C(X, Y)) :
    ClosedLoopHomotopy (p.map f.continuous) (q.map f.continuous) where
  toFun su := f (H su)
  continuous_toFun := f.continuous.comp H.continuous
  map_zero_left := fun u => congrArg f (H.apply_zero u)
  map_one_left := fun u => congrArg f (H.apply_one u)
  prop' := fun s => congrArg f (H.prop s)

theorem logIncrement_constant {z : ℂ} (nonzero : z ≠ 0) :
    HasLogIncrement (fun _ => z) 0 :=
  ⟨ContinuousMap.const I (Complex.log z), fun _ => Complex.exp_log nonzero, by simp⟩

theorem logIncrement_path_refl (x : NonzeroPlane) :
    HasLogIncrement (fun u => ((Path.refl x) u : ℂ)) 0 := logIncrement_constant x.2

theorem logIncrement_path_symm {x y : NonzeroPlane} {p : Path x y} {n : ℤ}
    (count : HasLogIncrement (fun u => (p u : ℂ)) n) :
    HasLogIncrement (fun u => (p.symm u : ℂ)) (-n) := by
  obtain ⟨L, projects, ends⟩ := count
  let lp : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  refine ⟨lp.symm.toContinuousMap, fun u => projects (unitInterval.symm u), ?_⟩
  change lp.symm 1 = lp.symm 0 + turn (-n)
  rw [lp.symm.target, lp.symm.source, turn_neg]
  linear_combination -ends

/-- Concatenation adds increments, after shifting the second logarithm
by an exact exponential period so that its start matches the first end. -/
theorem logIncrement_path_trans {x y z : NonzeroPlane} {p : Path x y} {q : Path y z} {m n : ℤ}
    (countP : HasLogIncrement (fun u => (p u : ℂ)) m)
    (countQ : HasLogIncrement (fun u => (q u : ℂ)) n) :
    HasLogIncrement (fun u => ((p.trans q) u : ℂ)) (m + n) := by
  obtain ⟨L, projectsL, endsL⟩ := countP
  obtain ⟨R, projectsR, endsR⟩ := countQ
  let diff := L 1 - R 0
  have expDiff : Complex.exp diff = 1 := by
    dsimp only [diff]
    rw [Complex.exp_sub, projectsL, projectsR]
    change (p 1 : ℂ) / (q 0 : ℂ) = 1
    rw [p.target, q.source]
    exact div_self y.2
  let lp : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  let rp : Path (L 1) (R 1 + diff) :=
    ⟨⟨fun u => R u + diff, R.continuous.add continuous_const⟩, by dsimp only [diff]; ring, rfl⟩
  refine ⟨(lp.trans rp).toContinuousMap, fun u => ?_, ?_⟩
  · change Complex.exp ((lp.trans rp) u) = ((p.trans q) u : ℂ)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with half
    · exact projectsL _
    · change Complex.exp (R _ + diff) = _
      rw [Complex.exp_add, expDiff, mul_one, projectsR]
  · change (lp.trans rp) 1 = (lp.trans rp) 0 + turn (m + n)
    rw [(lp.trans rp).target, (lp.trans rp).source, turn_add]
    dsimp only [diff]
    linear_combination endsL + endsR

/-- Exact increments add under pointwise multiplication of nonzero
complex curves. -/
theorem logIncrement_mul {f g : I → ℂ} {m n : ℤ}
    (first : HasLogIncrement f m) (second : HasLogIncrement g n) :
    HasLogIncrement (fun u => f u * g u) (m + n) := by
  obtain ⟨L, pL, eL⟩ := first
  obtain ⟨R, pR, eR⟩ := second
  refine ⟨⟨fun u => L u + R u, L.continuous.add R.continuous⟩, fun u => ?_, ?_⟩
  · change Complex.exp (L u + R u) = f u * g u
    rw [Complex.exp_add, pL, pR]
  · change L 1 + R 1 = L 0 + R 0 + turn (m + n)
    rw [turn_add]
    linear_combination eL + eR

theorem logIncrement_zpow {f : I → ℂ} {n : ℤ}
    (count : HasLogIncrement f n) (k : ℤ) :
    HasLogIncrement (fun u => f u ^ k) (k * n) := by
  obtain ⟨L, projects, ends⟩ := count
  refine ⟨⟨fun u => (k : ℂ) * L u, continuous_const.mul L.continuous⟩, fun u => ?_, ?_⟩
  · change Complex.exp ((k : ℂ) * L u) = f u ^ k
    rw [Complex.exp_int_mul, projects]
  · change (k : ℂ) * L 1 = (k : ℂ) * L 0 + turn (k * n)
    rw [turn_mul, ends, mul_add]

theorem logIncrement_finset_prod {ι : Type*} (s : Finset ι) (f : ι → I → ℂ) (n : ι → ℤ)
    (each : ∀ i ∈ s, HasLogIncrement (f i) (n i)) :
    HasLogIncrement (fun u => ∏ i ∈ s, f i u) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using logIncrement_constant (z := 1) one_ne_zero
  | insert i s absent ih =>
    have atI := each i (Finset.mem_insert_self i s)
    have rest := ih (fun j hj => each j (Finset.mem_insert_of_mem hj))
    have combine := logIncrement_mul atI rest
    simpa only [Finset.prod_insert absent, Finset.sum_insert absent] using combine

theorem positiveTurn_logIncrement : HasLogIncrement positiveTurn 1 := by
  refine ⟨⟨fun u => (2 * (Real.pi : ℂ) * Complex.I) * ((u : ℝ) : ℂ), by fun_prop⟩,
    fun _ => rfl, ?_⟩
  change (2 * (Real.pi : ℂ) * Complex.I) * (((1 : I) : ℝ) : ℂ) =
    (2 * (Real.pi : ℂ) * Complex.I) * (((0 : I) : ℝ) : ℂ) + turn 1
  simp [turn]

/-- The two winding projections; reflection literally interchanges
them by using 1 − z, rather than z − 1, in the second projection. -/
def aroundZero : C(PuncturedPlane, NonzeroPlane) :=
  ⟨fun z => ⟨(z : ℂ), z.2.1⟩, continuous_subtype_val.subtype_mk _⟩

def aroundOne : C(PuncturedPlane, NonzeroPlane) :=
  ⟨fun z => ⟨1 - (z : ℂ), sub_ne_zero.mpr z.2.2.symm⟩,
    (continuous_const.sub continuous_subtype_val).subtype_mk _⟩

end

end KiwiLean.R400.LoopLogIncrement
