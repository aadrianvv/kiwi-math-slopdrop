# Rank 7 R404: first eight strict endpoints

Partial, no badge. Native Lean 4.35.0, single-file strict amalgamation of five full original sources with six already compiled original imports. `-j1 -DwarningAsError=true --error=hasSorry`. All eight audited endpoints exactly propext, Classical.choice, Quot.sound. The true infinite-exterior record characteristic-function inequality is unconditional in its natural record data; the critical two-sided box estimate has precisely the critical Euclidean one-arm limit premise discharged separately by the native R398 theorem. No Stauffer near-critical limit is claimed.

## Kernel transcript

```text
START=2026-12-23T04:15:38Z
3b120a1c9f81126aaf8523167c96279c29487ffcf984201b0f5af658f4c9215c  KiwiLean/R404/Dec23FirstAggregate.lean
'KiwiLean.R404.Triangular.euclideanRadius_le_two_siteRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.box_arm_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.fixed_small_radius_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.critical_box_arms_from_disk_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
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
WALL=6.864 CPU=5.192+1.150
EXIT=0
END=2026-12-23T04:15:45Z
3b120a1c9f81126aaf8523167c96279c29487ffcf984201b0f5af658f4c9215c  KiwiLean/R404/Dec23FirstAggregate.lean
8c7400feb27f8d6ce4a68607ed46dee6608557b7d76a6b1b24a5c3b65430c06d  .lake/build/lib/lean/KiwiLean/R404/Dec23FirstAggregate.olean
```

## Exact checked source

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
