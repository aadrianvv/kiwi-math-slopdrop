# R404: terminal Fourier law, finite-radius differences, and raw four-box bootstrap

Partial progress only. The first six-import aggregate was kernel elaborated with strict options; its file rejected solely two missing side arguments to `measureReal_mono` in `box_arm_sandwich`. The unassumed `terminal_characteristic_le_wired` for the *actual* Bernoulli exterior, `terminal_conditional_wiredMassLaw`, `terminalPartition`, `terminalRecord_eq_preimage`, `fixed_small_radius_shell`, and the pointwise Euclidean-to-max radius inequality all printed exactly the three standard axioms. The failed file produced **no strictly successful object**. The box-arm sandwich and dependent critical disk transfer both printed `sorryAx` from the two failed side arguments, so neither counts as checked in this pass. Both side arguments are now explicit in the separately included corrected source. Do not mark the ranked result verified.

An independent mathematical source extension below gives the two-sided arm law at every microscopic integer scale by perturbing the true critical disk asymptotic via ordinary Russo. It gives the full physical Fourier differences at a fixed fraction and transfers them back to the original compact *volume* window. Finally the large-fraction *lower* arm uses an actual annular open circuit meeting the origin arm and a further corridor, not an incorrect monotonicity bound. This extension has not yet been elaborated. The four-arm probability is the actual unordered two-open two-closed box event, not left as an axiom in the source; the eventual sharp estimate is an explicit hypothesis. GPS quad-crossing convergence, clock normalization and the opposite tails remain separate unproved native obligations.

## First-pass compiler transcript

SHA-256 `a03e7ee392bff19feae3c426971fa3afd30360c9bc9bb8253e580fc5ce6716d2`.

```text
START=2026-12-23T04:03:45Z
c61fd5cb07ef9527725be121eb50195d1fa87e4c220e6b98ae0a8a2c6707af68  KiwiLean/R404/Dec23FirstAggregate.lean
KiwiLean/R404/Dec23FirstAggregate.lean:43:2: error: unsolved goals
case left.h₂
p : ↑(Icc 0 1)
L : ℕ
hL : 0 < L
⊢ autoParam ((siteLaw p) {ω | ↑L ≤ clusterRadius ω} ≠ ∞) measureReal_mono._auto_1
KiwiLean/R404/Dec23FirstAggregate.lean:48:2: error: unsolved goals
case right.h₂
p : ↑(Icc 0 1)
L : ℕ
hL : 0 < L
⊢ autoParam ((siteLaw p) {ω | EuclideanArm (↑L / 2) ω} ≠ ∞) measureReal_mono._auto_1
'KiwiLean.R404.Triangular.euclideanRadius_le_two_siteRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.box_arm_sandwich' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.fixed_small_radius_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.critical_box_arms_from_disk_limit' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirExploration.terminalRecord_eq_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirExploration.terminal_conditional_wiredMassLaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirExploration.terminalPartition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.ReservoirExploration.terminal_characteristic_le_wired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=103.207 CPU=13.395+20.744
EXIT=1
END=2026-12-23T04:05:29Z
```

## Exact first-pass aggregate source

SHA-256 `c61fd5cb07ef9527725be121eb50195d1fa87e4c220e6b98ae0a8a2c6707af68`.

```lean
import KiwiLean.R404.TriangularEuclideanDisk
import KiwiLean.R404.TriangularShell
import KiwiLean.R398.ArmDomain
import KiwiLean.R404.TriangularTerminalGeometry
import KiwiLean.R404.TriangularReservoirAtoms
import KiwiLean.R404.ReservoirCountable
/-! One-process strict source replay. The component source proofs are unchanged. -/
section R404_Dec23EuclideanMaxRadius
/-! The two physical radii differ by fixed factors. A single shared lattice
inequality is used by both the shortcut and pivotal branches (previously
they exported the same constant from disjoint modules). -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular

theorem euclideanRadius_le_two_siteRadius (s : Site) :
    euclideanRadius s ≤ 2*(siteRadius s:ℝ) := by
  let a := (s.1 : ℝ)
  let b := (s.2 : ℝ)
  let m := (siteRadius s : ℝ)
  have hc (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun q : ℤ => (q:ℝ)) (Int.natCast_natAbs z)
  have ha : |a| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_left s.1.natAbs s.2.natAbs)
  have hb : |b| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_right s.1.natAbs s.2.natAbs)
  have hm : 0 ≤ m := by positivity
  have ha₂ := (sq_le_sq₀ (abs_nonneg a) hm).2 ha
  have hb₂ := (sq_le_sq₀ (abs_nonneg b) hm).2 hb
  rw [sq_abs] at ha₂ hb₂
  have hab : a*b ≤ m*m := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hm)
  have he : euclideanRadius s ^ 2 = a^2+a*b+b^2 := euclideanRadius_sq s
  exact (sq_le_sq₀ (show 0 ≤ euclideanRadius s from norm_nonneg _) (by positivity)).mp
    (by nlinarith only [ha₂,hb₂,hab,he,sq_nonneg m])

/-- The box arm is sandwiched between the two Euclidean arms, for every
Bernoulli parameter, including 0 and 1, and every positive integer scale. -/
theorem box_arm_sandwich (p : Set.Icc (0:ℝ) 1) {L:ℕ} (hL:0<L) :
    (siteLaw p).real {ω | EuclideanArm (2*(L:ℝ)) ω} ≤
      (siteLaw p).real {ω | (L:ℝ≥0∞) ≤ clusterRadius ω} ∧
    (siteLaw p).real {ω | (L:ℝ≥0∞) ≤ clusterRadius ω} ≤
      (siteLaw p).real {ω | EuclideanArm ((L:ℝ)/2) ω} := by
  constructor
  · apply measureReal_mono
    rintro ω ⟨x,hx,far⟩
    have le : (L:ℝ) ≤ siteRadius x := by linarith only [far,euclideanRadius_le_two_siteRadius x]
    have nat : L ≤ siteRadius x := by exact_mod_cast le
    exact (show (L:ℝ≥0∞) ≤ (siteRadius x:ℝ≥0∞) by exact_mod_cast nat).trans (siteRadius_le_clusterRadius hx)
  · apply measureReal_mono
    intro ω hw
    obtain ⟨x,hx,walk⟩ := (le_clusterRadius_iff_hitsLayer hL).mp hw
    refine ⟨x,mem_originCluster_iff_walk.mpr (walk.mono inter_subset_left),?_⟩
    have dist := latticeRadius_le_twice_euclidean x
    rw [hx] at dist
    linarith

#print axioms euclideanRadius_le_two_siteRadius
#print axioms box_arm_sandwich
end KiwiLean.R404.Triangular
end
end R404_Dec23EuclideanMaxRadius
section R404_Dec23BoundedRadius
/-! An actual bounded-radius shell has a uniform finite volume support for all
Bernoulli parameters. This closes the microscopic dyadic scales not divisible
by four in the Fourier-scale construction, at every difference order. -/
noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal Classical Real
namespace KiwiLean.R404.Triangular
private theorem small_shell_support {r:ℝ} (hr:0<r) (p:Set.Icc (0:ℝ) 1) {n:ℕ} (hn:(latticeBox (2*r)).ncard<n):
    shellMass p r n=0:=by
  change (siteLaw p).real (shellFiber (radialShell clusterRadius r) clusterVolume n)=0
  have E:shellFiber (radialShell clusterRadius r) clusterVolume n=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨hit,vol⟩
    have le:=truncatedVolume_le_boxCount (2*r) ω
    rw [←truncatedVolume_eq_on_shell hr.le hit,vol] at le
    exact (not_le_of_gt hn) (by exact_mod_cast le)
  rw [E,measureReal_empty]

private theorem diff_vanish (q:ℕ→ℝ) (N:ℕ) (h:∀n,N<n→q n=0) (j n:ℕ) (hn:N<n) : diff j q n=0:=by
  induction j generalizing n with
  | zero=>exact h n hn
  | succ j ih=>rw [diff,ih (n+1) (by omega),ih n hn,sub_zero]

private theorem diff_prob_le (p:Set.Icc (0:ℝ) 1) (r:ℝ) (j n:ℕ):|diff j (shellMass p r) n| ≤ (2:ℝ)^j:=by
  induction j generalizing n with
  | zero=>
    change |(siteLaw p).real _| ≤ 2^0
    rw [abs_of_nonneg measureReal_nonneg,pow_zero]
    exact measureReal_le_one
  | succ j ih=>
    rw [diff,pow_succ]
    exact (abs_sub _ _).trans ((add_le_add (ih (n+1)) (ih n)).trans_eq (by ring))

theorem fixed_small_radius_shell (r:ℝ) (hr:0<r) (j:ℕ) (D e:ℝ):
    ∃C:ℝ,0≤C ∧ ∀(p:Set.Icc (0:ℝ) 1) (n:ℕ),0<n→
      |diff j (shellMass p r) n|≤C*r^(-e)*min 1 ((r^volumeExponent/(n:ℝ))^D) := by
  let N:=(latticeBox (2*r)).ncard
  let w (n:ℕ):ℝ:=r^(-e)*min 1 ((r^volumeExponent/(n:ℝ))^D)
  have pos (n:ℕ) (hn:0<n):0<w n:=by
    have pp:0<(n:ℝ):=by exact_mod_cast hn
    exact mul_pos (Real.rpow_pos_of_pos hr _) (lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hr _) pp) _))
  let C:=∑ n ∈ Finset.Icc 1 N,(2:ℝ)^j/w n
  have C0:0≤C:=Finset.sum_nonneg (fun n nh=>div_nonneg (by positivity) (pos n (Finset.mem_Icc.mp nh).1).le)
  refine ⟨C,C0,?_⟩
  intro p n hn
  rw [mul_assoc]
  change _ ≤ C*w n
  by_cases small:n≤N
  · have entry:(2:ℝ)^j/w n≤C:=Finset.single_le_sum (f:=fun a=>(2:ℝ)^j/w a)
      (fun a ha=>div_nonneg (by positivity) (pos a (Finset.mem_Icc.mp ha).1).le)
      (Finset.mem_Icc.mpr ⟨hn,small⟩)
    exact (diff_prob_le p r j n).trans ((div_le_iff₀ (pos n hn)).mp entry)
  · rw [diff_vanish _ N (fun _ q=>small_shell_support hr p q) j n (lt_of_not_ge small),abs_zero]
    exact mul_nonneg C0 (pos n hn).le

#print axioms fixed_small_radius_shell
end KiwiLean.R404.Triangular
end
end R404_Dec23BoundedRadius
section R404_Dec23CriticalMaxArm

/-! No percolation scaling-limit or comparison assumption is hidden in this
transfer. The single asymptotic premise is the Euclidean one-arm theorem
`R398.sharpOneArm`, whose direct native adapter lives in the optional tree.
The lower bound holds for every lattice scale, not just asymptotically. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem critical_box_arms_from_disk_limit {c : ℝ} (hc : 0<c)
    (lim : Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 c)) :
    ∃ K k : ℝ, 0<K ∧ 0<k ∧ ∀ L : ℕ, 0<L →
      (k*(L:ℝ)^(-armExponent) ≤ (siteLaw critical).real {ω | (L:ℝ≥0∞)≤clusterRadius ω}) ∧
      (siteLaw critical).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent) := by
  have ha : 0 < armExponent := by norm_num [armExponent]
  have low := lim.eventually (eventually_gt_nhds (show c/2 < c by linarith))
  have hi := lim.eventually (eventually_lt_nhds (show c<c+1 by linarith))
  obtain ⟨R,H⟩ := eventually_atTop.mp (low.and hi)
  let d : ℝ := max 2 R
  let A : ℝ := max (c+1) (d^armExponent)
  have d2 : 2≤d := le_max_left _ _
  have dR : R≤d := le_max_right _ _
  have dp : 0<d := by linarith
  have Ap : 0<A := (Real.rpow_pos_of_pos dp _).trans_le (le_max_right _ _)
  have upper (r : ℝ) (rp : 0<r) : diskProb r ≤ A*r^(-armExponent) := by
    rw [Real.rpow_neg rp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos rp _),mul_comm]
    by_cases large : R≤r
    · exact (H r large).2.le.trans (le_max_left _ _)
    · exact ((mul_le_of_le_one_right (Real.rpow_nonneg rp.le _) (show diskProb r≤1 from measureReal_le_one)).trans
        (Real.rpow_le_rpow rp.le ((lt_of_not_ge large).le.trans dR) ha.le)).trans (le_max_right _ _)
  refine ⟨A*2^armExponent,(c/2)*d^(-armExponent),by positivity,by positivity,?_⟩
  intro L hL
  have Lp : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  have L1 : 1≤(L:ℝ) := by exact_mod_cast hL
  have scale : R≤d*(L:ℝ) := dR.trans (le_mul_of_one_le_right dp.le L1)
  have ge : 2*(L:ℝ) ≤ d*(L:ℝ) := mul_le_mul_of_nonneg_right d2 Lp.le
  obtain ⟨small,big⟩ := box_arm_sandwich critical hL
  constructor
  · have lower_r : (c/2)*(d*(L:ℝ))^(-armExponent) ≤ diskProb (d*L) := by
      rw [Real.rpow_neg (mul_pos dp Lp).le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos dp Lp) _),mul_comm (diskProb _)]
      exact (H _ scale).1.le
    have mono : diskProb (d*(L:ℝ)) ≤ diskProb (2*L) :=
      measureReal_mono (fun _ ⟨x,hx,far⟩ => ⟨x,hx,ge.trans far⟩)
    rw [Real.mul_rpow dp.le Lp.le,←mul_assoc] at lower_r
    exact lower_r.trans (mono.trans small)
  · refine big.trans ((upper _ (half_pos Lp)).trans_eq ?_)
    rw [Real.div_rpow Lp.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
    ring

#print axioms critical_box_arms_from_disk_limit
end KiwiLean.R404.Triangular
end
end R404_Dec23CriticalMaxArm
section R404_TriangularTerminalRecords

/-! R404 §5: actual terminal-shell records. The exterior need not be
a finite configuration: only its selected mode, the set of globally
attached circuits, and the finite exterior cluster mass are recorded.
Resampling hidden face interiors leaves the complete record invariant. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular.ReservoirExploration

variable {M : Type*} {r : ℕ} (X : ReservoirExploration r M)

abbrev TerminalCode := (m : M) × (Finset (Fin (X.size m)) × ℕ)

instance [Countable M] : Countable X.TerminalCode := by
  unfold TerminalCode
  infer_instance

abbrev terminalLayout (q : X.TerminalCode) := X.layout q.1

def terminalAttached (m : M) (ω : Config) : Finset (Fin (X.size m)) :=
  Finset.univ.filter ((X.layout m).Attached ω)

theorem measurableSet_terminalAttached (m : M) (A : Finset (Fin (X.size m))) :
    MeasurableSet {ω | X.terminalAttached m ω = A} := by
  have he : {ω | X.terminalAttached m ω = A} =
      ⋂ i : Fin (X.size m), if i ∈ A then {ω | (X.layout m).Attached ω i}
        else {ω | (X.layout m).Attached ω i}ᶜ := by
    ext ω
    rw [mem_ofPred_eq, Finset.ext_iff, mem_iInter]
    apply forall_congr'
    intro i
    by_cases h : i ∈ A <;>
      simp [terminalAttached, h]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  split_ifs
  · exact (X.layout m).measurableSet_attached i
  · exact ((X.layout m).measurableSet_attached i).compl

def terminalRecord (q : X.TerminalCode) : Set Config :=
  {ω | X.select ω = q.1 ∧ ω ∈ terminalShell clusterRadius (r : ℝ) ∧
    X.terminalAttached q.1 ω = q.2.1 ∧ ((X.terminalLayout q).exteriorCluster ω).ncard = q.2.2}

theorem measurable_terminalRecord (q : X.TerminalCode) :
    MeasurableSet (X.terminalRecord q) :=
  (X.measurableSet_select_fiber q.1).inter
    ((terminalShell_measurable measurable_clusterRadius _).inter
      ((X.measurableSet_terminalAttached q.1 q.2.1).inter
        ((measurableSet_singleton q.2.2).preimage (X.terminalLayout q).measurable_exteriorMass_nat)))

theorem terminalRecord_of_agrees (hr : 0 < r) {q : X.TerminalCode} {ω ω' : Config}
    (hω : ω ∈ X.terminalRecord q)
    (he : Set.EqOn ω ω' (X.terminalLayout q).exterior) :
    ω' ∈ X.terminalRecord q := by
  obtain ⟨hmode,hshell,hattach,hmass⟩ := hω
  have hmode' : X.select ω' = q.1 := by
    have H := X.stable ω ω' (by
      rw [hmode]
      exact fun _ hx => he hx.1)
    exact H.trans hmode
  have ho : (X.terminalLayout q).BoundariesOpen ω := by
    change (X.layout q.1).BoundariesOpen ω
    rw [← hmode]
    exact X.opened ω
  have ho' : (X.terminalLayout q).BoundariesOpen ω' := by
    change (X.layout q.1).BoundariesOpen ω'
    rw [← hmode']
    exact X.opened ω'
  have hshell' := ((X.terminalLayout q).terminalShell_iff_agrees hr ho ho'
      (X.finite_interior q.1) (fun x hx => X.visible_layers q.1 x (Or.inl hx)) he).mp hshell
  have hC := (X.terminalLayout q).exteriorCluster_eq_of_agrees he
  refine ⟨hmode',hshell',?_,hC ▸ hmass⟩
  have hA : X.terminalAttached q.1 ω' = X.terminalAttached q.1 ω := by
    ext i
    simp only [terminalAttached, Finset.mem_filter, Finset.mem_univ, true_and,
      ReservoirGeometry.Attached]
    change (∃ x ∈ (X.terminalLayout q).boundary i, x ∈ (X.terminalLayout q).exteriorCluster ω') ↔ _
    rw [← hC]
  exact hA.trans hattach

def terminalRead (ω : Config) : X.TerminalCode :=
  ⟨X.select ω, X.terminalAttached (X.select ω) ω,
    ((X.layout (X.select ω)).exteriorCluster ω).ncard⟩

theorem terminalRead_eq_of_mem {q : X.TerminalCode} {ω : Config}
    (h : ω ∈ X.terminalRecord q) : X.terminalRead ω = q := by
  rcases q with ⟨m,A,k⟩
  obtain ⟨hm,_,hA,hk⟩ := h
  refine Sigma.ext hm ?_
  rcases hm with rfl
  exact heq_of_eq (Prod.ext hA hk)

theorem disjoint_terminalRecord : Pairwise (Disjoint on X.terminalRecord) := by
  intro i j h
  exact disjoint_left.mpr fun _ hi hj =>
    h ((X.terminalRead_eq_of_mem hi).symm.trans (X.terminalRead_eq_of_mem hj))

theorem terminalRecord_covers :
    (⋃ q : X.TerminalCode, X.terminalRecord q) =
      finiteShell (terminalShell clusterRadius (r : ℝ)) clusterVolume := by
  ext ω
  constructor
  · intro h
    obtain ⟨q,hq⟩ := mem_iUnion.mp h
    exact ⟨hq.2.1,(finite_radius_iff_finite_volume ω).mp hq.2.1.2⟩
  · rintro ⟨hs,_⟩
    exact mem_iUnion.mpr ⟨X.terminalRead ω,rfl,hs,rfl,rfl⟩

abbrev terminalMask (q : X.TerminalCode) :=
  maskEquiv (X.terminalLayout q).interior (X.terminalLayout q).disjoint

def terminalExteriorComplete (q : X.TerminalCode)
    (z : maskBlock (X.terminalLayout q).interior (none : Option (Fin (X.size q.1))) → Bool) :
    Config := fun x => if h : x ∈ (X.terminalLayout q).exterior then z ⟨x,h⟩ else false

theorem measurable_terminalExteriorComplete (q : X.TerminalCode) :
    Measurable (X.terminalExteriorComplete q) := by
  apply Measurable.of_eval
  intro x
  by_cases h : x ∈ (X.terminalLayout q).exterior
  · simpa only [terminalExteriorComplete, dite_eq_left h] using
      measurable_pi_apply (⟨x,h⟩ : maskBlock (X.terminalLayout q).interior
        (none : Option (Fin (X.size q.1))))
  · simpa only [terminalExteriorComplete, dite_eq_right h] using
      (measurable_const (a := false) : Measurable fun
        _ : (maskBlock (X.terminalLayout q).interior (none : Option (Fin (X.size q.1))) → Bool) => false)

def terminalExteriorTest (q : X.TerminalCode) :=
  (X.terminalExteriorComplete q) ⁻¹' (X.terminalRecord q)

theorem measurable_terminalExteriorTest (q : X.TerminalCode) :
    MeasurableSet (X.terminalExteriorTest q) :=
  (X.measurable_terminalRecord q).preimage (X.measurable_terminalExteriorComplete q)

theorem terminalRecord_eq_preimage (hr : 0 < r) (q : X.TerminalCode) :
    X.terminalRecord q =
      (infiniteSiteDissection (X.terminalMask q)) ⁻¹' (X.terminalExteriorTest q ×ˢ univ) := by
  ext ω
  let ω' := X.terminalExteriorComplete q (infiniteSiteDissection (X.terminalMask q) ω).1
  have he : Set.EqOn ω ω' (X.terminalLayout q).exterior := by
    intro x hx
    dsimp only [ω',terminalExteriorComplete,infiniteSiteDissection]
    rw [dite_eq_left hx]
    rfl
  change ω ∈ X.terminalRecord q ↔ ω' ∈ X.terminalRecord q ∧ _
  simp only [mem_univ,and_true]
  exact ⟨fun h => X.terminalRecord_of_agrees hr h he,
    fun h => X.terminalRecord_of_agrees hr h (fun x hx => (he hx).symm)⟩

def terminalCount (q : X.TerminalCode) : ℕ := Fintype.card ↥q.2.1

def terminalIndex (q : X.TerminalCode) (i : Fin (X.terminalCount q)) : Fin (X.size q.1) :=
  ((Fintype.equivFin ↥q.2.1).symm i).val

theorem terminalIndex_injective (q : X.TerminalCode) :
    Injective (X.terminalIndex q) :=
  Subtype.val_injective.comp (Fintype.equivFin ↥q.2.1).symm.injective

def terminalHiddenMass (q : X.TerminalCode) (i : Fin (X.terminalCount q)) (ω : Config) : ℕ :=
  (X.terminalLayout q).wiredMass (X.terminalIndex q i)
    ((X.terminalLayout q).restrictBits ω (X.terminalIndex q i))

theorem measurable_terminalHiddenMass (q : X.TerminalCode) (i : Fin (X.terminalCount q)) :
    Measurable (X.terminalHiddenMass q i) :=
  ((X.terminalLayout q).measurable_wiredMass
    (X.finite_interior q.1 (X.terminalIndex q i))).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem terminal_mass_add {q : X.TerminalCode} {ω : Config}
    (h : ω ∈ X.terminalRecord q) :
    (clusterVolume ω).toNat = q.2.2 + ∑ i, X.terminalHiddenMass q i ω := by
  have ho : (X.terminalLayout q).BoundariesOpen ω := by
    change (X.layout q.1).BoundariesOpen ω
    rw [← h.1]
    exact X.opened ω
  have hfin : (originCluster ω).Finite :=
    Set.encard_ne_top_iff.mp ((finite_radius_iff_finite_volume ω).mp h.2.1.2)
  rw [(X.terminalLayout q).volume_add_of_finite ho hfin,h.2.2.2]
  congr 1
  let f (i : Fin (X.size q.1)) := (X.terminalLayout q).wiredMass i ((X.terminalLayout q).restrictBits ω i)
  calc
    _ = ∑ i : ↥q.2.1, f i.val := by
      change (∑ i, if (X.terminalLayout q).Attached ω i then f i else 0) = ∑ i : ↥q.2.1, f i.val
      rw [← h.2.2.1,terminalAttached,Finset.sum_coe_sort,Finset.sum_filter]
    _ = ∑ i, X.terminalHiddenMass q i ω :=
      ((Fintype.equivFin ↥q.2.1).symm.sum_comp (fun i => f i.val)).symm

theorem terminalRecord_mass_eq_exterior (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1)
    (q : X.TerminalCode) :
    siteLaw p (X.terminalRecord q) =
      (Measure.infinitePi fun _ : maskBlock (X.terminalLayout q).interior
        (none : Option (Fin (X.size q.1))) => bernoulliMeasure true false p)
        (X.terminalExteriorTest q) := by
  let μe := Measure.infinitePi fun _ : maskBlock (X.terminalLayout q).interior
      (none : Option (Fin (X.size q.1))) => bernoulliMeasure true false p
  let μh := Measure.pi fun i : Fin (X.size q.1) => Measure.infinitePi fun _ :
      maskBlock (X.terminalLayout q).interior (some i) => bernoulliMeasure true false p
  have hm : MeasurePreserving (infiniteSiteDissection (X.terminalMask q)) (siteLaw p) (μe.prod μh) :=
    measurePreserving_infiniteSiteDissection (fun _ : Site => bernoulliMeasure true false p) (X.terminalMask q)
  rw [X.terminalRecord_eq_preimage hr q,
    ← Measure.map_apply hm.measurable ((X.measurable_terminalExteriorTest q).prod MeasurableSet.univ),
    hm.map_eq, Measure.prod_prod,measure_univ,mul_one]

theorem terminal_hidden_independent (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1)
    {q : X.TerminalCode} (hm : siteLaw p (X.terminalRecord q) ≠ 0) :
    iIndepFun (X.terminalHiddenMass q) (siteLaw p)[|X.terminalRecord q] := by
  have hμ := (X.terminalRecord_mass_eq_exterior hr p q) ▸ hm
  rw [X.terminalRecord_eq_preimage hr q]
  exact iIndepFun.precomp (g := X.terminalIndex q) (X.terminalIndex_injective q)
    (hidden_counts_independent p (X.terminalLayout q).interior (X.terminalLayout q).disjoint
      (X.measurable_terminalExteriorTest q) hμ
      (X := (X.terminalLayout q).wiredMass)
      (fun i => (X.terminalLayout q).measurable_wiredMass (X.finite_interior q.1 i)))

theorem terminal_conditional_wiredMassLaw (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1)
    {q : X.TerminalCode} (hm : siteLaw p (X.terminalRecord q) ≠ 0)
    (i : Fin (X.terminalCount q)) :
    Measure.map (X.terminalHiddenMass q i) (siteLaw p)[|X.terminalRecord q] =
      (X.terminalLayout q).wiredMassLaw (X.terminalIndex q i) p := by
  have hμ := (X.terminalRecord_mass_eq_exterior hr p q) ▸ hm
  let j := X.terminalIndex q i
  let μi := fun k : Fin (X.size q.1) =>
    Measure.infinitePi fun _ : maskBlock (X.terminalLayout q).interior (some k) => bernoulliMeasure true false p
  have hs := infiniteSite_hidden_product_law (fun _ : Site => bernoulliMeasure true false p)
    (X.terminalMask q) (X.measurable_terminalExteriorTest q) hμ
  have h : MeasurePreserving (fun ω : Config => (X.terminalLayout q).restrictBits ω j)
      (siteLaw p)[|(infiniteSiteDissection (X.terminalMask q)) ⁻¹' (X.terminalExteriorTest q ×ˢ univ)]
      ((X.terminalLayout q).interiorLaw j p) := (measurePreserving_eval μi j).comp hs
  rw [X.terminalRecord_eq_preimage hr q]
  change Measure.map ((X.terminalLayout q).wiredMass j ∘ fun ω => (X.terminalLayout q).restrictBits ω j)
    (siteLaw p)[|(infiniteSiteDissection (X.terminalMask q)) ⁻¹' (X.terminalExteriorTest q ×ˢ univ)] =
      (X.terminalLayout q).wiredMassLaw j p
  rw [← Measure.map_map ((X.terminalLayout q).measurable_wiredMass (X.finite_interior q.1 j)) h.measurable,
    h.map_eq, ReservoirGeometry.wiredMassLaw]

/-- The literal countable terminal record partition, with the original
hidden Bernoulli laws and the *untruncated* finite cluster volume. -/
def terminalPartition (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1) :
    ReservoirPartition (siteLaw p) (terminalShell clusterRadius (r : ℝ)) clusterVolume X.TerminalCode where
  record := X.terminalRecord
  measurable_record := X.measurable_terminalRecord
  disjoint_record := X.disjoint_terminalRecord
  covers := X.terminalRecord_covers
  count := X.terminalCount
  exteriorMass := fun q => q.2.2
  hiddenMass := X.terminalHiddenMass
  measurable_hidden := X.measurable_terminalHiddenMass
  mass_add := fun _ _ h => X.terminal_mass_add h
  independent_hidden := fun _ hm => X.terminal_hidden_independent hr p hm

#print axioms terminalRecord_eq_preimage
#print axioms terminal_conditional_wiredMassLaw
#print axioms terminalPartition

end KiwiLean.R404.Triangular.ReservoirExploration
end
end R404_TriangularTerminalRecords
section R404_Dec23TerminalIntegral
/-! An actual terminal exterior record has the original wired characteristic
function, including when its exterior is infinite. Its Fourier suppression
therefore requires no truncation of the finite cluster. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory
namespace KiwiLean.R404.Triangular.ReservoirExploration

theorem terminal_characteristic_le_wired {M:Type*} [Countable M] {r:ℕ}
    (X:ReservoirExploration r M) (hr:0<r) (p:Icc (0:ℝ) 1) (θ B:ℝ) {κ:ℝ} (hk:0≤κ)
    (wired:∀m i,‖∫ n,latticePhase θ n ∂(X.layout m).wiredMassLaw i p‖ ≤ Real.exp (-κ)) :
    ‖shellCharacteristic (lastShellMass p r) θ‖ ≤
      (siteLaw p).real ((X.terminalPartition hr p).badEvent B) +
      (siteLaw p).real (finiteShell (terminalShell clusterRadius (r:ℝ)) clusterVolume) * Real.exp (-(κ*B)) := by
  refine (X.terminalPartition hr p).countable_shellCharacteristic_le_bad_add
    (terminalShell_measurable measurable_clusterRadius _) measurable_clusterVolume θ hk ?_ B
  intro q hq i
  have move := X.terminal_conditional_wiredMassLaw hr p hq i
  have val:=wired q.1 (X.terminalIndex q i)
  change ‖∫ n,latticePhase θ n ∂(X.terminalLayout q).wiredMassLaw (X.terminalIndex q i) p‖ ≤ _ at val
  rw [←move,integral_map (X.measurable_terminalHiddenMass q i).aemeasurable
    (measurable_of_countable (latticePhase θ)).aestronglyMeasurable] at val
  exact val

#print axioms terminal_characteristic_le_wired
end KiwiLean.R404.Triangular.ReservoirExploration
end
end R404_Dec23TerminalIntegral
```

## Dec23EuclideanMaxRadius

SHA-256 `27054ccc1f78ee8b0271a36fb7626d8ad8aecafd0e24ca6045cd8843ff79986e`.

```lean
import KiwiLean.R404.TriangularEuclideanDisk
/-! The two physical radii differ by fixed factors. A single shared lattice
inequality is used by both the shortcut and pivotal branches (previously
they exported the same constant from disjoint modules). -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular

theorem euclideanRadius_le_two_siteRadius (s : Site) :
    euclideanRadius s ≤ 2*(siteRadius s:ℝ) := by
  let a := (s.1 : ℝ)
  let b := (s.2 : ℝ)
  let m := (siteRadius s : ℝ)
  have hc (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun q : ℤ => (q:ℝ)) (Int.natCast_natAbs z)
  have ha : |a| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_left s.1.natAbs s.2.natAbs)
  have hb : |b| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_right s.1.natAbs s.2.natAbs)
  have hm : 0 ≤ m := by positivity
  have ha₂ := (sq_le_sq₀ (abs_nonneg a) hm).2 ha
  have hb₂ := (sq_le_sq₀ (abs_nonneg b) hm).2 hb
  rw [sq_abs] at ha₂ hb₂
  have hab : a*b ≤ m*m := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hm)
  have he : euclideanRadius s ^ 2 = a^2+a*b+b^2 := euclideanRadius_sq s
  exact (sq_le_sq₀ (show 0 ≤ euclideanRadius s from norm_nonneg _) (by positivity)).mp
    (by nlinarith only [ha₂,hb₂,hab,he,sq_nonneg m])

/-- The box arm is sandwiched between the two Euclidean arms, for every
Bernoulli parameter, including 0 and 1, and every positive integer scale. -/
theorem box_arm_sandwich (p : Set.Icc (0:ℝ) 1) {L:ℕ} (hL:0<L) :
    (siteLaw p).real {ω | EuclideanArm (2*(L:ℝ)) ω} ≤
      (siteLaw p).real {ω | (L:ℝ≥0∞) ≤ clusterRadius ω} ∧
    (siteLaw p).real {ω | (L:ℝ≥0∞) ≤ clusterRadius ω} ≤
      (siteLaw p).real {ω | EuclideanArm ((L:ℝ)/2) ω} := by
  constructor
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨x,hx,far⟩
    have le : (L:ℝ) ≤ siteRadius x := by linarith only [far,euclideanRadius_le_two_siteRadius x]
    have nat : L ≤ siteRadius x := by exact_mod_cast le
    exact (show (L:ℝ≥0∞) ≤ (siteRadius x:ℝ≥0∞) by exact_mod_cast nat).trans (siteRadius_le_clusterRadius hx)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hw
    obtain ⟨x,hx,walk⟩ := (le_clusterRadius_iff_hitsLayer hL).mp hw
    refine ⟨x,mem_originCluster_iff_walk.mpr (walk.mono inter_subset_left),?_⟩
    have dist := latticeRadius_le_twice_euclidean x
    rw [hx] at dist
    linarith

#print axioms euclideanRadius_le_two_siteRadius
#print axioms box_arm_sandwich
end KiwiLean.R404.Triangular
```

## Dec23FourArmFisherBootstrap

SHA-256 `ddc9b0e213784969a4fec66e86cb0bd6224753600925e56a96596ed1f4dac46e`.

```lean
import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.TriangularFourInduction
import KiwiLean.R404.TriangularRectPivotalUpper

/-! A single uncoloured-order four-box power estimate, on the ordinary
intermediate parameters, is enough for the *two-sided* near-critical
one-arm law at every microscopic integer radius and the actual two-colour
rectangle Russo input. No near-critical arm lower bound, triple-path
probability, RSW or macroscopic limit is an assumption of this bootstrap.
The cost in `small` is a scalar and is made small by a fixed fractional
radius in any compact near-critical parameter window. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Pivotal
open KiwiLean.R398.Arm

private theorem flip_inside_span {p u : Icc (0:ℝ) 1} (hu : (u:ℝ)∈paramSpan p) :
    (unitInterval.symm u:ℝ)∈paramSpan (unitInterval.symm p) := by
  change 1-(u:ℝ)∈Ioo (min (1/2) (1-(p:ℝ))) (max (1/2) (1-(p:ℝ)))
  change (u:ℝ)∈Ioo (min (1/2) (p:ℝ)) (max (1/2) (p:ℝ)) at hu
  rcases le_total (p:ℝ) (1/2) with le|le
  · rw [min_eq_right le,max_eq_left le] at hu
    rw [min_eq_left (by linarith : 1/2≤1-(p:ℝ)),max_eq_right (by linarith : 1/2≤1-(p:ℝ))]
    exact ⟨by linarith only [hu.2],by linarith only [hu.1]⟩
  · rw [min_eq_left le,max_eq_right le] at hu
    rw [min_eq_right (by linarith : 1-(p:ℝ)≤1/2),max_eq_left (by linarith : 1-(p:ℝ)≤1/2)]
    exact ⟨by linarith only [hu.2],by linarith only [hu.1]⟩

/-- The flipped three-arm bound uses change of measure, not a tacit
alternation assumption about the arm colors. -/
theorem FourReady.rectangle {p q u : Icc (0:ℝ) 1} {r K M D : ℝ} {L:ℕ}
    (h:FourReady p r K M D) (env:CriticalEnvelope M D) (hK:1≤K)
    (close:|(q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|)
    (hu:(u:ℝ)∈paramSpan q) (size:(L:ℝ)≤2*r) :
    RectPivotal.RectArmPower u L (tripleCoeff M D K) := by
  have pos := hK.trans (tripleCoeff_ge hK M D)
  have white := h.multi env hK close u hu
  have black := h.multi env hK (show |(unitInterval.symm q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)| by rwa [reflected_radius]) (unitInterval.symm u) (flip_inside_span hu)
  refine ⟨pos,fun x t ht st=>white.four x t ht ((Nat.cast_le.mpr st).trans size),
    fun x s t hs st hi=>white.three x s t hs st ((Nat.cast_le.mpr hi).trans size),?_⟩
  intro x s t hs st hi
  have me := (reads_threeAnnulus x s t).asColors.measurableSet ((finite_boxAround x t).subset inter_subset_left)
  have eq := (measurePreserving_flipColors u).measureReal_preimage me.nullMeasurableSet
  exact eq.trans_le (black.three x s t hs st ((Nat.cast_le.mpr hi).trans size))

/-- Uniform-in-radius absolute perturbation from criticality. The bound is
at the *actual* radius x, stronger than just testing x=bR for fixed b. -/
theorem FourReady.scaled_disk_error {p q : Icc (0:ℝ) 1} {r K M D x : ℝ}
    (h:FourReady p r K M D) (env:CriticalEnvelope M D) (hK:1≤K)
    (close:|(q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|)
    (xlarge:65536≤x) (size:x≤r) :
    |x^armExponent*euclideanArmProb q x-x^armExponent*diskProb x|
      ≤ |(p:ℝ)-(critical:ℝ)|*(pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))*r^(3/4:ℝ)) := by
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have xp:0<x := by linarith
  have Vk:1≤V:=hK.trans (tripleCoeff_ge hK M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans Vk).trans (completeCoeff_ge _ _ _))
  have raw : |euclideanArmProb q x-euclideanArmProb critical x| ≤ |(q:ℝ)-(critical:ℝ)|*(B*x^(3/4-armExponent)) := by
    apply euclideanArm_pivotal_bound_abs xp critical q
    intro u hu
    have cl:|(u:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)| := (closer ⟨hu.1.le,hu.2.le⟩).trans close
    obtain ⟨lo,hi⟩ := moderate (cl.trans h.range) (show (u:ℝ)∈closedSpan u from ⟨min_le_right _ _,le_max_right _ _⟩)
    have half:halfArm u x M := by
      intro y yp lim
      exact h.point env hK y yp (by linarith only [lim,size,yp]) u cl
    exact (env.armPower Vk lo hi ((h.multi env hK close u hu).mono size) half).pivotal_sum xlarge
  calc
    _ = |euclideanArmProb q x-euclideanArmProb critical x|*x^armExponent := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg xp.le _),criticalArmProb_eq,mul_comm]
    _ ≤ |(q:ℝ)-(critical:ℝ)|*(B*x^(3/4-armExponent))*x^armExponent :=
      mul_le_mul_of_nonneg_right raw (Real.rpow_nonneg xp.le _)
    _ = |(q:ℝ)-(critical:ℝ)|*(B*x^(3/4:ℝ)) := by
      rw [mul_assoc,mul_assoc,←Real.rpow_add xp,sub_add_cancel]
    _ ≤ _ := mul_le_mul close (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow xp.le size (by norm_num)) B0)
      (mul_nonneg B0 (Real.rpow_nonneg xp.le _)) (abs_nonneg _)

/-- The amplitude is bounded *below* uniformly for all positive box scales
up to a fixed fraction. Monotonicity transfers the asymptotic disk lower
bound at dL even when L is small. -/
theorem near_box_arms_all_integer_scales {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) {M D K:ℝ}
    (env:CriticalEnvelope M D) (hK:1≤K):
    ∃ d k U:ℝ, 2≤d ∧ 0<k ∧ 0<U ∧ ∀ {p:Icc (0:ℝ) 1} {r:ℝ}
      (ready:FourReady p r K M D), |(p:ℝ)-(critical:ℝ)|*
        (pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))*r^(3/4:ℝ))≤c/4 →
      ∀L:ℕ,0<L→d*(L:ℝ)≤r →
        k*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ∧
        (siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ≤ U*(L:ℝ)^(-armExponent) := by
  obtain ⟨r₀,good⟩:=eventually_atTop.mp (lim.eventually (eventually_gt_nhds (show c/2<c by linarith)))
  let d:ℝ:=max 65536 r₀
  have d0:65536≤d:=le_max_left _ _
  have dp:0<d:=by linarith
  have d2:2≤d:=by linarith
  have M0:0<M+1:=by linarith only [env.big,Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<65536) armExponent]
  refine ⟨d,(c/4)*d^(-armExponent),(M+1)*2^armExponent,d2,by positivity,by positivity,?_⟩
  intro p r h small L hp room
  have Lp:0<(L:ℝ):=by exact_mod_cast hp
  have L1:1≤(L:ℝ):=by exact_mod_cast hp
  have bigger:d≤d*(L:ℝ):=le_mul_of_one_le_right dp.le L1
  obtain ⟨sand1,sand2⟩:=box_arm_sandwich p hp
  have cmp:= (h.scaled_disk_error env hK (q:=p) le_rfl (d0.trans bigger) room).trans small
  have lim' := good (d*L) ((le_max_right _ _).trans bigger)
  have low:(c/4)*(d*(L:ℝ))^(-armExponent)≤euclideanArmProb p (d*L):=by
    rw [Real.rpow_neg (mul_pos dp Lp).le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos dp Lp) _),mul_comm (euclideanArmProb _ _)]
    linarith only [(abs_le.mp cmp).1,lim']
  rw [Real.mul_rpow dp.le Lp.le,←mul_assoc] at low
  have sc:2*(L:ℝ)≤d*L:=mul_le_mul_of_nonneg_right d2 Lp.le
  have mono:euclideanArmProb p (d*L)≤euclideanArmProb p (2*L):=
    measureReal_mono (fun _ ⟨x,hx,far⟩=>⟨x,hx,sc.trans far⟩)
  refine ⟨low.trans (mono.trans sand1),?_⟩
  have bound:=h.point env hK ((L:ℝ)/2) (half_pos Lp) (by linarith only [sc,room,Lp]) p le_rfl
  have hi:euclideanArmProb p ((L:ℝ)/2)≤(M+1)*((L:ℝ)/2)^(-armExponent):=by
    rw [Real.rpow_neg (half_pos Lp).le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (half_pos Lp) _),mul_comm]
    exact bound
  refine sand2.trans (hi.trans_eq ?_)
  rw [Real.div_rpow Lp.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
  ring

#print axioms FourReady.rectangle
#print axioms FourReady.scaled_disk_error
#print axioms near_box_arms_all_integer_scales
end KiwiLean.R404.Triangular.Pivotal
```

## Dec23FisherWindowFromFourArms

SHA-256 `2da25fab1f400496077ea851b2f1444e5a2dba1bbea2bba6012767fda682c5af`.

```lean
import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R404.Dec23FourierGeometry

/-! The full finite-scale Fisher input at one fixed *fraction* of the
observation scale follows from a single four-arm upper bound. That
fraction may depend on the compact near-critical parameter budget, not
on the observation radius, tested size, dyadic level or derivative. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

def FourBoxWindow (p:ℝ→Icc (0:ℝ) 1) (Λ b K:ℝ) : Prop :=
  ∀ᶠ R:ℝ in atTop, |(p R:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) ∧
    ∀u:Icc (0:ℝ) 1,(u:ℝ)∈paramSpan (p R) → FourPower u (b*R) K

private theorem finite_radius_budget {C Λ b₀ e:ℝ} (C0:0≤C) (Λ0:0≤Λ) (b0:0<b₀) (e0:0<e):
    ∃ b:ℝ,0<b ∧ b≤b₀ ∧ Λ*C*b^(3/4:ℝ)≤e := by
  let L:=Λ*C+1
  let b:=min b₀ ((e/L)^(4/3:ℝ))
  have Lp:0<L:=by unfold L; positivity
  have bpos:0<b:=lt_min b0 (Real.rpow_pos_of_pos (div_pos e0 Lp) _)
  have pay:b^(3/4:ℝ)≤e/L:=by
    calc _ ≤ ((e/L)^(4/3:ℝ))^(3/4:ℝ):=Real.rpow_le_rpow bpos.le (min_le_right _ _) (by norm_num)
         _ = _ := by rw [←Real.rpow_mul (div_pos e0 Lp).le,show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one]
  refine ⟨b,bpos,min_le_left _ _,?_⟩
  exact (mul_le_mul (by unfold L; linarith : Λ*C≤L) pay (Real.rpow_nonneg bpos.le _) Lp.le).trans_eq (by field_simp [Lp.ne'])

private theorem reflected_near {p:Icc (0:ℝ) 1} {x:ℝ} (h:|(p:ℝ)-(critical:ℝ)|≤x):
    |(unitInterval.symm p:ℝ)-1/2|≤x := (reflected_radius p).le.trans h

private theorem strip_clip {p:Icc (0:ℝ) 1} {q:ℝ} {m:ℕ} (h:StripWindow p q m):
    StripWindow p (min q 1) m := ⟨lt_min h.pos zero_lt_one,fun n a b=>(min_le_left _ _).trans (h.lower n a b)⟩

theorem fisher_at_fraction_from_four_boxes {c η Λ b₀ K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Λ0:0≤Λ) (b₀p:0<b₀) (K1:1≤K) {p:ℝ→Icc (0:ℝ) 1} (input:FourBoxWindow p Λ b₀ K):
    ∃ δ:ℝ,0<δ ∧ FisherGeometry (fun T => p (T/δ)) := by
  obtain ⟨M,D,env⟩:=criticalEnvelope_of_disk hc hη disk
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have V1:1≤V:=K1.trans (tripleCoeff_ge K1 M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans V1).trans (completeCoeff_ge _ _ _))
  obtain ⟨b,bp,bb,pay⟩:=finite_radius_budget B0 Λ0 b₀p (lt_min zero_lt_one (show 0<c/4 by positivity))
  obtain ⟨d,k,U,d2,kp,Up,arms⟩:=near_box_arms_all_integer_scales hc (disk.limit hη) env K1
  have dp:0<d:=by linarith
  let δ:=b/d
  have δp:0<δ:=div_pos bp dp
  obtain ⟨a,q,ap,qp,_,strip⟩:=exists_stripWindow_scale Λ0 V1 bp
  let J:=max 100 ⌈3*δ/a⌉₊
  let v:ℝ:=min q 1
  let A:=v^(2*J+1)
  have A0:0<A:=pow_pos (lt_min qp zero_lt_one) _
  have A1:A≤1:=pow_le_one₀ (lt_min qp zero_lt_one).le (min_le_right _ _)
  have Jbig:100≤J:=le_max_left _ _
  have Ja:3*δ≤(J:ℝ)*a:= (div_le_iff₀ ap).mp ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 100 ⌈3*δ/a⌉₊)))
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have posScale:∀ᶠ R:ℝ in atTop, 2≤a*R:=
    ((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  have usable:∀ᶠ R:ℝ in atTop,(1/4:ℝ)≤(p R:ℝ) ∧ (1/4:ℝ)≤1-(p R:ℝ) ∧
      ∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤δ*R→FisherPublishedInputs s 80 (p R) U k (A^4) A (A^4) (A^4) A := by
    filter_upwards [input,posScale,eventually_gt_atTop (0:ℝ),decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))]
      with R cond height Rp tiny
    have near:=cond.1
    have cost:|(p R:ℝ)-(critical:ℝ)|*(B*(b*R)^(3/4:ℝ))≤min 1 (c/4):=by
      calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(B*(b*R)^(3/4:ℝ)):=mul_le_mul_of_nonneg_right near (mul_nonneg B0 (Real.rpow_nonneg (mul_pos bp Rp).le _))
           _ = Λ*B*b^(3/4:ℝ):=by rw [Real.mul_rpow bp.le Rp.le,Real.rpow_neg Rp.le]; field_simp [(Real.rpow_pos_of_pos Rp (3/4:ℝ)).ne']
           _ ≤ _ := pay
    have ready:FourReady (p R) (b*R) K M D:=⟨near.trans tiny.le,cost.trans (min_le_left _ _),fun u hu=>(cond.2 u hu).mono (mul_le_mul_of_nonneg_right bb Rp.le)⟩
    have span (q':Icc (0:ℝ) 1) (cl:|(q':ℝ)-(critical:ℝ)|≤|(p R:ℝ)-(critical:ℝ)|):
        ∀u:Icc (0:ℝ) 1,(u:ℝ)∈Ioo (min (q':ℝ) (1/2)) (max (q':ℝ) (1/2))→RectArmPower u ⌊b*R⌋₊ V:=by
      intro u hu
      refine ready.rectangle env K1 cl ?_ ?_
      simpa only [paramSpan,show (critical:ℝ)=1/2 from rfl,min_comm (q':ℝ),max_comm (q':ℝ)] using hu
      exact (Nat.floor_le (mul_pos bp Rp).le).trans (by linarith only [mul_pos bp Rp])
    let m:=⌊a*R⌋₊
    have m1:1≤m:=Nat.le_floor (by linarith)
    have red:=strip_clip (strip (by linarith only [height]) near (span (p R) le_rfl))
    have black:=strip_clip (strip (by linarith only [height]) (reflected_near near) (span (unitInterval.symm (p R)) (reflected_radius _).le))
    have hi:=abs_le.mp ready.range
    have ce:(critical:ℝ)=1/2:=rfl
    refine ⟨by linarith only [hi.1,ce],by linarith only [hi.2,ce],?_⟩
    intro s hs size
    have Lroom (L:ℕ) (lvl:L≤4*s):d*(L:ℝ)≤b*R:=by
      have Lhs:(L:ℝ)≤δ*R:=(by exact_mod_cast lvl : (L:ℝ)≤((4*s:ℕ):ℝ)).trans size
      calc _ ≤ d*(δ*R):=mul_le_mul_of_nonneg_left Lhs dp.le
           _ = b*R:=by unfold δ; field_simp
    have cmp:=arms ready (cost.trans (min_le_right _ _))
    apply fisher_from_true_strips (fun L hL lvl=>(cmp L hL (Lroom L lvl)).2) (fun L hL lvl=>(cmp L hL (Lroom L lvl)).1) red black hs m1 Jbig (by decide)
    have aHalf:a*R/2≤(m:ℝ):=by linarith only [Nat.lt_floor_add_one (a*R),height]
    have w := mul_le_mul_of_nonneg_right Ja Rp.le
    have v := mul_le_mul_of_nonneg_left aHalf (Nat.cast_nonneg J)
    have s6:(6*(s:ℝ))≤(J:ℝ)*(m:ℝ):=by push_cast at size; linarith only [size,w,v]
    exact_mod_cast s6
  refine ⟨δ,δp,U,k,A^4,A,A^4,A^4,A,1/4,Up.le,kp,by positivity,A0,A1,by positivity,by positivity,A0,by norm_num,?_⟩
  have time:Tendsto (fun T:ℝ=>T/δ) atTop atTop:=by
    simpa only [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr δp)
  filter_upwards [time.eventually usable] with T ht
  refine ⟨ht.1,ht.2.1,fun s hs size=>ht.2.2 s hs ?_⟩
  have eq:δ*(T/δ)=T:=by field_simp [δp.ne']
  rwa [eq]

#print axioms fisher_at_fraction_from_four_boxes
end KiwiLean.R404.Triangular
```

## Dec23NearCriticalLocalInput

SHA-256 `5cc260effe054393855ea261e64e98844e8acaa181d76d855fe2c389361ba4e2`.

```lean
import KiwiLean.R404.Dec23FisherWindowFromFourArms
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R398.GlobalLowest
/-! Returning from the *single* small physical fraction δR to the original
compact volume window preserves both the exact lattice floor and every
order of discrete differentiation. Therefore the full window Fourier
input does not require the independent upper/lower one-arm hypotheses. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

def spatialFractionPath {lam:ℝ} (P:NearCriticalSpatialPath lam) {δ:ℝ} (δp:0<δ):
    NearCriticalSpatialPath (δ^(3/4:ℝ)*lam) where
  p T:=P.p (T/δ)
  parameter T:=δ^(3/4:ℝ)*P.parameter (T/δ)
  parameter_limit:=by
    have H:Tendsto (fun T:ℝ=>T/δ) atTop atTop:=by
      simpa only [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr δp)
    exact (P.parameter_limit.comp H).const_mul _
  parameter_eq:=by
    have H:Tendsto (fun T:ℝ=>T/δ) atTop atTop:=by
      simpa only [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr δp)
    filter_upwards [H.eventually P.parameter_eq,eventually_gt_atTop (0:ℝ)] with T ht Tp
    rw [ht,Real.div_rpow Tp.le δp.le,Real.rpow_neg δp.le,div_inv_eq_mul]
    ring

theorem transfer_window_eq10_from_fraction {lam δ a b:ℝ} (P:NearCriticalSpatialPath lam) (δp:0<δ)
    (H:HasWindowEq10 (spatialFractionPath P δp) (a/δ^volumeExponent) (b/δ^volumeExponent)):
    HasWindowEq10 P a b:=by
  intro j
  let e:=armExponent+volumeExponent*(1+(j:ℝ))
  obtain ⟨A,hA,hyp⟩:=H j
  have du:0<δ^volumeExponent:=Real.rpow_pos_of_pos δp _
  have de:0<δ^e:=Real.rpow_pos_of_pos δp _
  refine ⟨A/δ^e,div_nonneg hA de.le,?_⟩
  have Htime:Tendsto (fun R:ℝ=>δ*R) atTop atTop:=(tendsto_const_mul_atTop_of_pos δp).mpr tendsto_id
  filter_upwards [Htime.eventually hyp,eventually_gt_atTop (0:ℝ)] with R hR Rp k lo hi
  have same (x:ℝ):(δ*R)^volumeExponent*(x/δ^volumeExponent)=R^volumeExponent*x:=by
    rw [Real.mul_rpow δp.le Rp.le]
    field_simp [du.ne']
  have bd:=hR k (by rwa [same]) (by rwa [same])
  have timeEq:(δ*R)/δ=R:=by field_simp [δp.ne']
  change |(δ*R)^e*diff j (fullVolumeMass (P.p ((δ*R)/δ))) k|≤A at bd
  rw [timeEq,Real.mul_rpow δp.le Rp.le,mul_assoc,abs_mul,abs_of_pos de,mul_comm (δ^e)] at bd
  exact (le_div_iff₀ de).mpr bd

/-- All difference estimates at the original, unshifted physical scale on
arbitrary volume windows with positive lower end. This is obtained from
the one genuine sharp four-arm test alone, plus the (native R398)
critical disk prefactor; it assumes no topological scaling limit. -/
theorem full_window_eq10_from_four_boxes {c η Λ b₀ K lam:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Λ0:0≤Λ) (bp:0<b₀) (K1:1≤K) (P:NearCriticalSpatialPath lam)
    (input:FourBoxWindow P.p Λ b₀ K) {a b:ℝ} (ap:0<a):
    HasWindowEq10 P a b:=by
  obtain ⟨δ,δp,geom⟩:=fisher_at_fraction_from_four_boxes hc hη disk Λ0 bp K1 input
  have sides : ∀ s : ℕ, 0<s → CrosscutTwoSides s := fun _ hs r =>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  have shell:=exact_window_shells_of_geometry simpleOuterFaceBoundary sides (spatialFractionPath P δp) geom
  exact transfer_window_eq10_from_fraction P δp (hasWindowEq10_of_shellEstimates
    (div_pos ap (Real.rpow_pos_of_pos δp volumeExponent)) _ shell)

#print axioms transfer_window_eq10_from_fraction
#print axioms full_window_eq10_from_four_boxes
end KiwiLean.R404.Triangular
```

## Dec23ArmWindowPropagation

SHA-256 `6f7c2dc8231a08198832a630cdd82520a42b2785fe9fad29b1748cbfa0e4335f`.

```lean
import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R404.TriangularFreshInwardSearch
/-! An arm lower bound at a small physical fraction extends to a larger
fixed fraction using literal Harris gluing; monotonicity alone gives the
opposite inequality and would not suffice. The open annular circuit
intersects both the origin arm and the left-to-right corridor. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

private theorem extended_arm_subset {t L:ℕ} (ht:20≤t) (hL:t<L):
    (fullPlaneArm 0 (t+1) ∩ openSurroundingCircuit 0 t) ∩ horizontalRect 0 0 L (t/4) ⊆ fullPlaneArm 0 L := by
  rintro ω ⟨⟨⟨z,hz,wz⟩,C,openC⟩,x,y,hx,hy,w⟩
  have iy: L≤latticeDist 0 y:=by
    change L≤siteRadius (y-0)
    rw [sub_zero]
    apply le_trans _ (le_max_left y.1.natAbs y.2.natAbs)
    simpa [hy]
  have xB:=w.1.2
  have yb : 0≤x.2 ∧ x.2≤((t/4:ℕ):ℤ) := by simpa [axisRectangle] using xB.2
  have inner : x∈C.inside:=C.inner_box_inside ht (by
    apply mem_boxAround_zero.mpr
    change max x.1.natAbs x.2.natAbs ≤ t/4
    exact max_le (by simp [hx]) (by omega))
  have zout:z∉C.inside:=by intro he; have f:latticeDist 0 z≤t:=C.inside_subset_box he; omega
  have yout:y∉C.inside:=by intro he; have f:latticeDist 0 y≤t:=C.inside_subset_box he; omega
  obtain ⟨a,ha,wa⟩:=walk_hits_circuit wz (C.val.center_mem_inside C.property.1.1) zout
  obtain ⟨b,hb,wb⟩:=walk_hits_circuit (w.mono inter_subset_left) inner yout
  exact ⟨y,iy,(((wa.trans ((C.val.walk_vertices ha hb).mono openC)).trans (walk_reverse wb)).trans (w.mono inter_subset_left))⟩

/-- A one-arm lower estimate at t+1 costs just five RSW occurrences to
reach L, uniformly in the microscopic and macroscopic scales and in p. -/
theorem StripWindow.propagate_origin_arm {p:Icc (0:ℝ) 1} {q:ℝ} {m t L J:ℕ}
    (S:StripWindow p q m) (hm:1≤m) (ht:20≤t) (hJ:20≤J) (long:t<L)
    (shape:L≤J*(t/4)) (width:L≤J*m) (circ:2*t≤J*m) :
    (siteLaw p).real (fullPlaneArm 0 (t+1))*(q^(2*J+1))^5 ≤
      (siteLaw p).real (fullPlaneArm 0 L) := by
  let a:=q^(2*J+1)
  have ap:0≤a:=pow_nonneg S.pos.le _
  have one: a^4 ≤ (siteLaw p).real (openSurroundingCircuit 0 t):=S.open_circuit hm _ ht hJ circ
  have two: a ≤ (siteLaw p).real (horizontalRect 0 0 L (t/4)):=S.horizontal hm _ _ (by omega) (by omega) shape width
  have hA:IncreasingColors (fullPlaneArm 0 (t+1)):=by
    rintro ω ν ⟨z,hz,w⟩ inc
    exact ⟨z,hz,w.mono (fun i hi=>inc i hi)⟩
  have fA:=finite_boxAround 0 (t+1)
  have fB:=finite_circuitTestBand 0 t
  have fC:=axisRectangle_finite 0 0 L (t/4)
  have lA:=(reads_fullPlaneArm 0 (t+1)).asColors
  have lB:=readsColors_openSurroundingCircuit 0 t
  have lC:=local_reads (local_horizontalRect 0 0 L (t/4))
  have hB:=openSurroundingCircuit_increasing 0 t
  have hC:=upper_increasing (upper_horizontalRect 0 0 L (t/4))
  have AB:=siteLaw_finite_harris p fA fB lA lB hA hB
  have ABC:=siteLaw_finite_harris p (fA.union fB) fC (lA.inter lB) lC (hA.inter hB) hC
  change _*a^5≤_
  rw [pow_succ,←mul_assoc]
  exact ((mul_le_mul ((mul_le_mul_of_nonneg_left one measureReal_nonneg).trans AB) two ap measureReal_nonneg).trans ABC).trans
    (measureReal_mono (extended_arm_subset ht long))

#print axioms StripWindow.propagate_origin_arm
end KiwiLean.R404.Triangular
```

## Dec23MacroscopicArmWindow

SHA-256 `f138745ff4f2a4ed4d595337c3ffe05ee21a0336157d99eb8ee9f90189f15541`.

```lean
import KiwiLean.R404.Dec23ArmWindowPropagation
/-! An all-scale lower estimate from one fraction of the window, with
no monotonicity assumption in the Bernoulli parameter. This is the
direction not provided by the earlier upper-only SpatialArmWindow. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
open RectPivotal

theorem two_sided_arms_widen {a δ b q k U:ℝ} (ap:0<a) (δp:0<δ) (bp:0<b)
    (qp:0<q) (q1:q≤1) (kp:0<k) (Up:0<U):
    ∃ k' U':ℝ,0<k' ∧ 0<U' ∧ ∀ᶠ R:ℝ in atTop, ∀p:Set.Icc (0:ℝ) 1,
      StripWindow p q ⌊a*R⌋₊ →
      (∀ L:ℕ,0<L→(L:ℝ)≤δ*R→k*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
        (siteLaw p).real (fullPlaneArm 0 L)≤U*(L:ℝ)^(-armExponent)) →
      ∀L:ℕ,0<L→(L:ℝ)≤b*R→k'*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 L) ∧
        (siteLaw p).real (fullPlaneArm 0 L)≤U'*(L:ℝ)^(-armExponent) := by
  let u:=min (δ/4) (b/4)
  have up:0<u:=lt_min (by positivity) (by positivity)
  have uδ:u≤δ/4:=min_le_left _ _
  have ub:u≤b/4:=min_le_right _ _
  let Y:=max 1 (2*b/u)
  have Y1:1≤Y:=le_max_left _ _
  have Yp:0<Y:=zero_lt_one.trans_le Y1
  let J:=max 100 (max ⌈16*b/u⌉₊ ⌈4*b/a⌉₊)
  have J1:100≤J:=le_max_left _ _
  have Ju:16*b≤(J:ℝ)*u:=(div_le_iff₀ up).mp ((Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_left ⌈16*b/u⌉₊ ⌈4*b/a⌉₊).trans (le_max_right 100 _))))
  have Ja:4*b≤(J:ℝ)*a:=(div_le_iff₀ ap).mp ((Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_right ⌈16*b/u⌉₊ ⌈4*b/a⌉₊).trans (le_max_right 100 _))))
  let v:=q^(2*J+1)
  have vp:0<v:=pow_pos qp _
  have v1:v≤1:=pow_le_one₀ qp.le q1
  have v5:0<v^5:=pow_pos vp _
  have v5le:v^5≤1:=pow_le_one₀ vp.le v1
  have ae:0≤armExponent:=by norm_num [armExponent]
  have Yu:1≤Y^armExponent:=Real.one_le_rpow Y1 ae
  refine ⟨k*v^5,U*Y^armExponent,mul_pos kp v5,mul_pos Up (Real.rpow_pos_of_pos Yp _),?_⟩
  have blow (w:ℝ) (wp:0<w) (n:ℝ):∀ᶠ R:ℝ in atTop,n≤w*R:=
    ((tendsto_const_mul_atTop_of_pos wp).mpr tendsto_id).eventually (eventually_ge_atTop _)
  filter_upwards [blow u up 160,blow a ap 2,eventually_gt_atTop (0:ℝ)] with R uR aR Rp p strip local L Lp size
  let t:=⌊u*R⌋₊
  let m:=⌊a*R⌋₊
  have tHi:(t:ℝ)≤u*R:=Nat.floor_le (mul_pos up Rp).le
  have tLow:u*R<(t:ℝ)+1:=Nat.lt_floor_add_one _
  have mLow:a*R<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have ht:20≤t:=Nat.le_floor (by linarith)
  have mh:1≤m:=Nat.le_floor (by linarith)
  have small:((t+1:ℕ):ℝ)≤δ*R:=by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right uδ Rp.le,tHi,uR]
  have hL:0<(L:ℝ):=by exact_mod_cast Lp
  by_cases near:(L:ℝ)≤δ*R
  · obtain ⟨lo,hi⟩:=local L Lp near
    refine ⟨(mul_le_mul_of_nonneg_right (mul_le_of_le_one_right kp.le v5le) (by positivity)).trans lo,
      hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right Up.le Yu) (by positivity))⟩
  · have tl : t+1≤L:=by exact_mod_cast (small.trans (le_of_not_ge near))
    have fin := local (t+1) (Nat.succ_pos _) small
    have rr : 0<((t+1:ℕ):ℝ):=by positivity
    have wJ: (16*b)*R≤(J:ℝ)*(u*R):=by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right Ju Rp.le
    have wA: (4*b)*R≤(J:ℝ)*(a*R):=by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right Ja Rp.le
    have t8:t≤8*(t/4):=by omega
    have t16:u*R≤16*((t/4:ℕ):ℝ):=by
      have z: (t:ℝ)≤8*((t/4:ℕ):ℝ):=by exact_mod_cast t8
      linarith only [z,tLow,uR]
    have m2:a*R≤2*(m:ℝ):=by linarith
    have hshape:L≤J*(t/4):=by
      have z := mul_le_mul_of_nonneg_left t16 (Nat.cast_nonneg J)
      exact_mod_cast (show (L:ℝ)≤(J:ℝ)*((t/4:ℕ):ℝ) by nlinarith only [size,wJ,z])
    have hwidth:L≤J*m:=by
      have z := mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg J)
      exact_mod_cast (show (L:ℝ)≤(J:ℝ)*(m:ℝ) by nlinarith only [size,wA,z,hL])
    have hcirc:2*t≤J*m:=by
      have z:=mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg J)
      have v:=mul_le_mul_of_nonneg_right ub Rp.le
      exact_mod_cast (show 2*(t:ℝ)≤(J:ℝ)*(m:ℝ) by nlinarith only [tHi,v,wA,z,mul_pos bp Rp])
    have grow:=strip.propagate_origin_arm mh ht (by omega : 20≤J) (by omega) hshape hwidth hcirc
    have rpow:=Real.rpow_le_rpow_of_nonpos rr (show ((t+1:ℕ):ℝ)≤L by exact_mod_cast tl) (neg_nonpos.mpr ae)
    have shell : (siteLaw p).real (fullPlaneArm 0 L)≤(siteLaw p).real (fullPlaneArm 0 (t+1)) :=
      measureReal_mono (fun _ ⟨x,hx,w⟩=>⟨x,tl.trans hx,w⟩)
    have Ybound:(L:ℝ)≤Y*((t+1:ℕ):ℝ):=by
      have v:2*b≤Y*u:=(div_le_iff₀ up).mp (le_max_right _ _)
      have A:=mul_le_mul_of_nonneg_right v Rp.le
      have B:=mul_le_mul_of_nonneg_left tLow.le Yp.le
      push_cast
      nlinarith only [size,A,B,mul_pos bp Rp]
    have hi:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL Ybound (neg_nonpos.mpr ae)) (Real.rpow_nonneg Yp.le armExponent)
    rw [Real.mul_rpow Yp.le rr.le,←mul_assoc,←Real.rpow_add Yp,add_neg_cancel,Real.rpow_zero,one_mul] at hi
    constructor
    · calc k*v^5*(L:ℝ)^(-armExponent) = (k*(L:ℝ)^(-armExponent))*v^5 := by ring
           _ ≤ _ := ((mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left rpow kp.le).trans fin.1) v5.le).trans grow)
    · exact shell.trans (fin.2.trans ((mul_le_mul_of_nonneg_left hi Up.le).trans_eq (by ring)))

#print axioms two_sided_arms_widen
end KiwiLean.R404.Triangular
```

