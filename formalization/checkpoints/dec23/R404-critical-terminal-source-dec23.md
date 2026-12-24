# Rank 7 / R404: terminal Fourier law and critical lattice-local Fisher route

**Source-stage checkpoint. Not a completed or verified R404 result.** The 11 exact source files below are an overlay on the existing R404/R398 formalizations (Lean 4.35.0). New statements without a matched successful receipt are explicitly *not yet kernel-verified*. The original R404 result is the strictly positive near-critical local profile, continuous in the two-sided window, with all weighted tails. This checkpoint does not establish that result.

The new terminal shell has no bounded exterior: it sums the exact wired law over its countable genuine Bernoulli exterior records. A finite-support proof handles dyadic radii 1 and 2, which cannot be written as 4s for positive integral s. Ordinary two-color strip estimates generate the actual FISHER primitives. The critical specialization uses the native R398 Euclidean one-arm theorem and native RSW to bound every normalized forward difference of the exact critical cluster-size law; it asserts boundedness, not a local limit, critical tail constant, strict positivity, or a full near-critical assertion. The two older geometry modules now import their *single* common two-radius lemma rather than declaring the same global symbol twice. The direct optional adapter requires the existing optional R398 toolchain as documented in its own tree.

No external percolation theorem is declared as a Lean axiom. The genuine remaining general inputs include the actual compatible GPS near-critical macroscopic quad-crossing convergence, finite-range sharp arm/clock comparison, outside-reference exponential rectangle tails, and positive-record crossings. Published sources: Garban, Pete, Schramm, *The scaling limits of near-critical and dynamical percolation* (JEMS; arXiv:1305.5526), and Du, Gao, Li, Zhuang, *Sharp asymptotics for arm probabilities in critical planar percolation* (arXiv:2205.15901); this latter citation is not an identification of the unordered four-box event with the alternating four-arm event. Any native implementation must establish that comparison.

## Exact files and status

### `KiwiLean/R404/Dec23EuclideanMaxRadius.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `7d08020fa391ee994082deac65f91766b8ecfea9b626dc5b1399c86bdd693f70`.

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
```

### `KiwiLean/R404/TriangularPivotalScales.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `2070fb898860079f38f8b9083c787fa2301cd84de2ab02ed167a0cb540a35681`.

```lean
import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.TriangularPivotalArmEvents
import KiwiLean.R404.TriangularArmIndependence

/-! # Source, bulk, and cutoff-band site tests for the Russo estimate

These deterministic containments connect the circular cutoff to
finite max-norm arm tests with buffers. In the bulk there is a
source arm, a four-arm box at the pivot, and an exterior annular
one-arm. Near the cutoff there is a source arm and a disjoint
polychromatic three-arm annulus at a separate scale. -/

namespace KiwiLean.R404.Triangular

open Set Relation Function
open scoped Classical
noncomputable section

theorem euclideanRadius_latticeDist_le (x y : Site) :
    euclideanRadius y≤euclideanRadius x+2*(latticeDist x y:ℝ) := by
  have norm : euclideanRadius y≤euclideanRadius x+euclideanRadius (y-x) := by
    have e : y=x+(y-x) := by abel
    conv_lhs => rw [e]
    unfold euclideanRadius
    rw [equilateral_add]
    exact norm_add_le _ _
  exact norm.trans (by
    unfold latticeDist
    have h := euclideanRadius_le_two_siteRadius (y-x)
    linarith only [h])

theorem euclideanRadius_le_two_latticeDist_zero (x : Site) :
    euclideanRadius x≤2*(latticeDist 0 x:ℝ) := by
  simpa only [euclideanRadius_zero,zero_add] using euclideanRadius_latticeDist_le 0 x

namespace Pivotal

def OpenAnnulus (ω : Config) (x : Site) (s t : ℕ) : Prop :=
  ∃ a b, latticeDist x a=s ∧ latticeDist x b=t ∧
    Walk (openSites ω ∩ (boxAround x t ∩ (boxAround x (s-1))ᶜ)) a b

namespace CircuitWitness

variable {r : ℝ} {x : Site} {ω : Config} (W : CircuitWitness r x ω)

theorem target_outside_box {t : ℕ} (margin : euclideanRadius x+2*(t:ℝ)<r) :
    W.target∉boxAround x t := by
  intro hit
  have le : (latticeDist x W.target:ℝ)≤t := by exact_mod_cast (show latticeDist x W.target≤t from hit)
  linarith only [W.target_radius,euclideanRadius_latticeDist_le x W.target,le,margin]

theorem segment_raw_open {i j k : ℕ} (hj : j≤W.path.length) (hk : k≤W.path.length)
    (kx : W.path.getVert k=x) (off : k∉Icc i j) :
    W.path.getVert '' Icc i j ⊆ openSites ω := by
  have h := W.open_segment hj hk kx off
  intro z hz
  have H := h hz
  by_cases same : z=x
  · subst z
    have no : (Function.update ω x false) x=true := H
    rw [Function.update_self] at no
    contradiction
  · simpa only [openSites,mem_ofPred_eq,Function.update_of_ne same] using H

include W in
theorem source_arm {u : ℕ} (hx : x≠0) (buf : u+1<latticeDist 0 x) :
    ω ∈ fullPlaneArm 0 u := by
  obtain ⟨k,kp,hk,kx⟩ := W.index hx
  have e := W.path.adj_getVert_succ (show k-1<W.path.length by omega)
  rw [show k-1+1=k by omega,kx] at e
  have tri := (latticeDist_triangle 0 (W.path.getVert (k-1)) x).trans
    (Nat.add_le_add_left (adjacent_latticeDist_le_one e) _)
  have G := walk_interval W.path (Nat.zero_le (k-1)) (show k-1≤W.path.length by omega)
  rw [W.path.getVert_zero] at G
  exact ⟨_,by omega,G.mono (W.segment_raw_open (by omega) hk kx (by simp; omega))⟩

theorem far_origin_annulus {s t : ℕ} (hs : 2≤s) (hst : s≤t)
    (gap : latticeDist 0 x+1<s) (outside : W.target∉boxAround 0 t) :
    OpenAnnulus ω 0 s t := by
  obtain ⟨k,kx,hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp W.pivot_on_path
  have hlt : k<W.path.length := by
    refine lt_of_le_of_ne hk ?_
    intro eq
    rw [eq,W.path.getVert_length] at kx
    exact outside (kx.symm ▸ (show latticeDist 0 x≤t by omega))
  have e := W.path.adj_getVert_succ hlt
  rw [kx] at e
  have tri := (latticeDist_triangle 0 x (W.path.getVert (k+1))).trans
    (Nat.add_le_add_left (adjacent_latticeDist_le_one e) _)
  have G := walk_interval W.path (show k+1≤W.path.length by omega) le_rfl
  rw [W.path.getVert_length] at G
  have openG := G.mono (W.segment_raw_open le_rfl hk kx (by simp))
  obtain ⟨b,hb,P⟩ := walk_first_hit_radius_prefix openG
    (show W.path.getVert (k+1)∈boxAround 0 t from (show latticeDist 0 (W.path.getVert (k+1))≤t by omega))
    outside
  obtain ⟨a,ha,R⟩ := after_last_inner (show 1≤s by omega) P
    (show W.path.getVert (k+1)∈boxAround 0 (s-1) from (show latticeDist 0 (W.path.getVert (k+1))≤s-1 by omega))
    (show b∉boxAround 0 (s-1) from fun e => (show ¬ latticeDist 0 b≤s-1 by rw [hb]; omega) e)
  refine ⟨a,b,ha,hb,?_⟩
  simpa only [Set.inter_assoc] using R

end CircuitWitness

theorem bulk_tests {r : ℝ} {x : Site} {ω : Config} {u k s t : ℕ}
    (hr : 0<r) (hx : x≠0) (piv : armPivotal r x ω)
    (hu : u+1<latticeDist 0 x) (hk : 1≤k) (near : k<latticeDist x 0)
    (margin : euclideanRadius x+2*(k:ℝ)<r) (hs : 2≤s) (hst : s≤t)
    (gap : latticeDist 0 x+1<s) (out : 2*(t:ℝ)<r) :
    ω∈fullPlaneArm 0 u ∧ FourBox (Function.update ω x false) x k ∧ OpenAnnulus ω 0 s t := by
  obtain ⟨W⟩ := exists_circuitWitness hr hx piv
  have target : W.target∉boxAround 0 t := by
    intro ht
    have b : (latticeDist 0 W.target:ℝ)≤t := by exact_mod_cast (show latticeDist 0 W.target≤t from ht)
    linarith only [b,W.target_radius,euclideanRadius_le_two_latticeDist_zero W.target,out]
  exact ⟨W.source_arm hx hu,W.fourBox hx hk (not_le_of_gt near) (W.target_outside_box margin),
    W.far_origin_annulus hs hst gap target⟩

theorem outer_tests {r : ℝ} {x : Site} {ω : Config} {u s t : ℕ}
    (hr : 0<r) (hx : x≠0) (piv : armPivotal r x ω)
    (hu : u+1<latticeDist 0 x) (hs : 2≤s) (hst : s≤t) (ho : t<latticeDist x 0) :
    ω∈fullPlaneArm 0 u ∧ ThreeAnnulus ω x s t := by
  obtain ⟨W⟩ := exists_circuitWitness hr hx piv
  exact ⟨W.source_arm hx hu,W.threeAnnulus hx hs hst (not_le_of_gt ho)⟩

theorem outer_tests_with_inner {r : ℝ} {x : Site} {ω : Config} {u k s t : ℕ}
    (hr : 0<r) (hx : x≠0) (piv : armPivotal r x ω)
    (hu : u+1<latticeDist 0 x) (hk : 1≤k) (hkt : k≤t)
    (margin : euclideanRadius x+2*(k:ℝ)<r) (hs : 2≤s) (hst : s≤t) (ho : t<latticeDist x 0) :
    ω∈fullPlaneArm 0 u ∧ FourBox (Function.update ω x false) x k ∧ ThreeAnnulus ω x s t := by
  obtain ⟨W⟩ := exists_circuitWitness hr hx piv
  exact ⟨W.source_arm hx hu,
    W.fourBox hx hk (not_le_of_gt (hkt.trans_lt ho)) (W.target_outside_box margin),
    W.threeAnnulus hx hs hst (not_le_of_gt ho)⟩

end Pivotal

#print axioms Pivotal.bulk_tests
#print axioms Pivotal.outer_tests_with_inner

end
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/TriangularEuclideanShortcut.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `6272d7c02dfbb03617351ce16a61087db2fd5501f6aa4115cb908b6d3a8477fb`.

```lean
import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.TriangularShortcutPower
import KiwiLean.R404.TriangularEuclideanArmConditioning

/-! R404 SHORTCUTS §2: the literal equilateral near-revisit,
large-intervening-diameter criterion sits inside the discrete
grid shortcut-error event. Explicit radius comparisons separate
the mesh rounding from the macroscopic probability estimate. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem scaledEquilateral_latticeDist_comparison {R : ℝ} (hR : 0 < R) (x y : Site) :
    (latticeDist x y : ℝ) ≤ 2*(R*dist (scaledEquilateral R x) (scaledEquilateral R y)) ∧
      R*dist (scaledEquilateral R x) (scaledEquilateral R y) ≤ 2*(latticeDist x y : ℝ) := by
  rw [dist_comm,dist_scaledEquilateral_eq hR,← mul_div_assoc,mul_comm R, mul_div_cancel_right₀ _ hR.ne']
  exact ⟨latticeRadius_le_twice_euclidean (y-x),euclideanRadius_le_two_siteRadius (y-x)⟩

private theorem scaledEquilateral_zero (R : ℝ) : scaledEquilateral R 0 = 0 := by
  have h0 : equilateral 0 = 0 := norm_eq_zero.mp euclideanRadius_zero
  rw [scaledEquilateral,h0,smul_zero]

def euclideanBadShortcutEvent (R W δ γ d η : ℝ) : Set Config :=
  {ω | ∃ (a b : Site) (p : latticeWalkGraph.Walk a b) (k l m₁ m₂ : ℕ),
    p.IsPath ∧ (∀ z ∈ p.support, z ∈ openSites ω) ∧
    0 < k ∧ k < l ∧ l < p.length ∧
    k ≤ m₁ ∧ m₁ ≤ l ∧ k ≤ m₂ ∧ m₂ ≤ l ∧
    ‖scaledEquilateral R (p.getVert k)‖ ≤ W ∧
    dist (scaledEquilateral R (p.getVert k)) (scaledEquilateral R (p.getVert l)) ≤ δ ∧
    γ ≤ dist (scaledEquilateral R (p.getVert k)) (scaledEquilateral R (p.getVert 0)) ∧
    γ ≤ dist (scaledEquilateral R (p.getVert k)) (scaledEquilateral R (p.getVert p.length)) ∧
    d < dist (scaledEquilateral R (p.getVert m₁)) (scaledEquilateral R (p.getVert m₂)) ∧
    ¬Walk (openSites ω ∩ locatedDisk R (scaledEquilateral R (p.getVert k)) η) (p.getVert k) (p.getVert l)}

theorem euclideanBadShortcut_subset_discrete {R W δ γ d η : ℝ} {B s t T : ℕ}
    (hR : 0 < R) (hW : 2*(R*W) ≤ (B : ℝ)) (hδ : 2*(R*δ) ≤ (s : ℝ))
    (hγ : 2*((t+s : ℕ) : ℝ) < R*γ) (hd : 4*((t+s : ℕ) : ℝ) < R*d)
    (hδd : δ ≤ d/2) (hη : 2*((T+s : ℕ) : ℝ) ≤ R*η) :
    euclideanBadShortcutEvent R W δ γ d η ⊆ badShortcutEvent B s t T := by
  rintro ω ⟨a,b,p,k,l,m₁,m₂,hPath,hOpen,hk,hkl,hl,hkm₁,hm₁l,hkm₂,hm₂l,hNorm,hNear,hA,hB,hDia,hNo⟩
  let x := p.getVert k
  let y := p.getVert l
  let dxy (u v : Site) := dist (scaledEquilateral R u) (scaledEquilateral R v)
  have hD₁ : ∃ m, k ≤ m ∧ m ≤ l ∧ d/2 < dxy x (p.getVert m) := by
    by_cases h : d/2 < dxy x (p.getVert m₁)
    · exact ⟨m₁,hkm₁,hm₁l,h⟩
    · refine ⟨m₂,hkm₂,hm₂l,?_⟩
      have H := dist_triangle (scaledEquilateral R (p.getVert m₁))
        (scaledEquilateral R x) (scaledEquilateral R (p.getVert m₂))
      rw [dist_comm (scaledEquilateral R (p.getVert m₁)) (scaledEquilateral R x)] at H
      exact (show d/2 < dxy x (p.getVert m₂) by linarith only [hDia,H,le_of_not_gt h])
  obtain ⟨m,hkm,hml,hM⟩ := hD₁
  have hDpos : 0 < d := by
    have H : 0 ≤ (4 : ℝ)*((t+s : ℕ) : ℝ) := by positivity
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hR.le h)) (H.trans_lt hd)
  have hkm' : k < m := by
    by_contra hn
    have H : m = k := by omega
    rw [H] at hM
    simp only [dxy,x,dist_self] at hM
    linarith only [hDpos,hM]
  have hml' : m < l := by
    by_contra hn
    have H : m = l := by omega
    rw [H] at hM
    linarith only [hM,hNear,hδd]
  have hCenter : x ∈ boxAround 0 B := by
    change latticeDist 0 x ≤ B
    have H := (scaledEquilateral_latticeDist_comparison hR 0 x).1
    rw [scaledEquilateral_zero,dist_zero_left] at H
    exact_mod_cast H.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm hR.le) (by norm_num)).trans hW)
  have hNear' : y ∈ boxAround x s := by
    change latticeDist x y ≤ s
    exact_mod_cast ((scaledEquilateral_latticeDist_comparison hR x y).1.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNear hR.le) (by norm_num))).trans hδ
  have hDistFar {z : Site} (H : 2*((t+s : ℕ) : ℝ) < R*dxy x z) :
      z ∉ boxAround x (t+s) := by
    intro hz
    have H₀ : (latticeDist x z : ℝ) ≤ ((t+s : ℕ) : ℝ) := by exact_mod_cast (show latticeDist x z ≤ t+s from hz)
    have H₁ := (scaledEquilateral_latticeDist_comparison hR x z).2
    linarith only [H,H₀,H₁]
  have hNo' : ¬Walk (openSites ω ∩ boxAround x (T+s)) x y := by
    intro H
    apply hNo
    refine H.mono (inter_subset_inter Subset.rfl ?_)
    intro z hz
    change dist (scaledEquilateral R z) (scaledEquilateral R x) ≤ η
    rw [dist_comm]
    have H₀ : (latticeDist x z : ℝ) ≤ ((T+s : ℕ) : ℝ) := by exact_mod_cast (show latticeDist x z ≤ T+s from hz)
    have H₁ := (scaledEquilateral_latticeDist_comparison hR x z).2
    have hh : R*dist (scaledEquilateral R x) (scaledEquilateral R z) ≤ R*η := by
      linarith only [H₀,H₁,hη]
    exact le_of_mul_le_mul_left hh hR
  exact ⟨a,b,p,k,m,l,hPath,hOpen,hk,hkm',hml',hl,hCenter,hNear',
    hDistFar (hγ.trans_le (mul_le_mul_of_nonneg_left hA hR.le)),
    hDistFar (hγ.trans_le (mul_le_mul_of_nonneg_left hB hR.le)),
    hDistFar (by
      have hh := mul_lt_mul_of_pos_left hM hR
      linarith only [hh,hd]),hNo'⟩

theorem measureReal_euclideanBadShortcut_power {R W δ γ d η : ℝ} {B s t T : ℕ}
    (p : Set.Icc (0 : ℝ) 1) (hR : 0 < R)
    (hW : 2*(R*W) ≤ (B : ℝ)) (hδ : 2*(R*δ) ≤ (s : ℝ))
    (hγ : 2*((t+s : ℕ) : ℝ) < R*γ) (hd : 4*((t+s : ℕ) : ℝ) < R*d)
    (hδd : δ ≤ d/2) (hη : 2*((T+s : ℕ) : ℝ) ≤ R*η)
    (hs : 0 < s) (hsB : s ≤ B) (hst : 2*s+1 < t) (htT : t+1 ≤ T)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hSix : ∀ i : boxAround 0 (B/s+1),
      (siteLaw p).real {ω | AnnularShortcutSixArms ω (shortcutGridCenter s i.val) (2*s+1) t} ≤
        C * (((2*s+1 : ℕ) : ℝ)/(t : ℝ))^(2+β)) :
    (siteLaw p).real (euclideanBadShortcutEvent R W δ γ d η) ≤
      25*C*(3 : ℝ)^(2+β)*((B : ℝ)/(t : ℝ))^2*((s : ℝ)/(t : ℝ))^β :=
  (measureReal_mono (euclideanBadShortcut_subset_discrete hR hW hδ hγ hd hδd hη)).trans
    (measureReal_badShortcut_power p hs hsB hst htT hC hβ hSix)

#print axioms euclideanBadShortcut_subset_discrete
#print axioms measureReal_euclideanBadShortcut_power

end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23CriticalMaxArm.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `6881719ea3f454204e7a1ba78cb0b79798372361590a3035fa9cd5adcf717934`.

```lean
import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R398.ArmDomain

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
```

### `KiwiLean/R404/Dec23BoundedRadius.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `b230c5b0a2b1f2efb9e8a9da5401fd1fc3de161a135231d7251bc7b61167073d`.

```lean
import KiwiLean.R404.TriangularShell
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
```

### `KiwiLean/R404/Dec23TerminalIntegral.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `aebc4fac0678e71d7ac2fb629d8492dd7ad5ee65d86b5734ee0af6855f6f1e12`.

```lean
import KiwiLean.R404.TriangularTerminalRecords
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
```

### `KiwiLean/R404/Dec23ActualTerminalShell.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `904b4482a75dc418574e1e66ecf10a22be64c7e357d32451841b91cc8be3b5b4`.

```lean
import KiwiLean.R404.Dec23TerminalIntegral
import KiwiLean.R404.TriangularTerminalAttachment
import KiwiLean.R404.TriangularTerminalPhase
import KiwiLean.R404.TriangularFisherActualEnvelope
/-! The last dyadic spatial shell, on the actual triangular Bernoulli law.
No diameter cutoff on the exterior and no Fourier, phase, attachment, or local
limit hypothesis. The same ordinary finite-scale crossing/arm estimates used
for bounded shells suffice for this genuinely infinite-exterior branch. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory
namespace KiwiLean.R404.Triangular
open RectangleCrossing

theorem finiteTerminal_mass_le_of_originArm {s : ℕ} {p : Set.Icc (0 : ℝ) 1}
    {K : ℝ} (h : (siteLaw p).real {ω | ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω} ≤
      K * ((4*s : ℕ) : ℝ)^(-armExponent)) :
    (siteLaw p).real (finiteShell (terminalShell clusterRadius ((4*s : ℕ) : ℝ)) clusterVolume) ≤
      K * ((4*s : ℕ) : ℝ)^(-armExponent) := by
  refine (measureReal_mono ?_).trans h
  rintro ω ⟨hω,_⟩
  simpa only [mem_ofPred_eq,ENNReal.ofReal_natCast] using hω.1

theorem exists_actual_terminal_fourier {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ E ≥ 0, ∃ γ > 0, ∀ {s : ℕ}, 0 < s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0 : ℝ) 1, ε ≤ (p : ℝ) → ε ≤ 1 - (p : ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ShellFourierEnvelope (lastShellMass p ((4*s : ℕ) : ℝ))
        (E * ((4*s : ℕ) : ℝ)^(-armExponent)) γ ((4*s : ℕ) : ℝ) volumeExponent := by
  obtain ⟨α,hα,hαπ,hαhi,hαlo⟩ := exists_fisher_alpha hK hk
  obtain ⟨κ,hκ,hPhase⟩ := exists_uniform_grid_wired_phase_gap hK hk hShield hε hα ht₀ hαπ hαhi hαlo
  let T := fisherWidthCeiling α t₀
  let s₀ := 1920*T
  let η := (c₁*c₂*c₃/2)/s₀
  let c := (attachmentRate*(c₁*c₂*c₃))/s₀
  let A := K*(20 : ℝ)^armExponent
  let Cbad := 4*A*c₀⁻¹
  let γ := reservoirRate κ η c
  let E := reservoirPrefactor κ η c s₀ K Cbad
  have hT : 0 < T := fisherWidthCeiling_pos hα t₀
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hc : 0 < c := by have h := attachmentRate_pos; dsimp [c]; positivity
  have hCbad : 0 ≤ Cbad := by unfold Cbad A; positivity
  refine ⟨E,reservoirPrefactor_nonneg hK hCbad,γ,reservoirRate_pos hκ hη hc,?_⟩
  intro s hs hSides p hp hp' H θ hθI
  let R : ℕ := 4*s
  let r : ℝ := R
  let u := fisherFrequencyUnit θ
  let L := r*u
  have hR : 0 < R := by dsimp [R]; omega
  have hr : 0 < r := by change (0 : ℝ) < (R : ℝ); exact_mod_cast hR
  have hL : 0 ≤ L := mul_nonneg hr.le (fisherFrequencyUnit_nonneg θ)
  have hπ : |θ| ≤ π := abs_le.mpr hθI
  have hMass := finiteTerminal_mass_le_of_originArm (H.arm_upper R hR le_rfl)
  have hExp : -(γ*r) * |θ|^(1/volumeExponent) = -(γ*L) := by
    unfold L u fisherFrequencyUnit
    ring
  change _ ≤ (E * r^(-armExponent)) * Real.exp (-(γ*r) * |θ|^(1/volumeExponent))
  rw [hExp]
  have hSmallBound : ‖shellCharacteristic (lastShellMass p r) θ‖ ≤ K * r^(-armExponent) :=
    (norm_measuredShellCharacteristic_le_mass (terminalShell_measurable measurable_clusterRadius r)
      measurable_clusterVolume θ).trans hMass
  by_cases hBig : s₀ < L
  · have hNonzero : θ ≠ 0 := by
      intro h
      have hzero : u = 0 := by rw [show u = |θ|^(1/volumeExponent) from rfl,h,abs_zero,
        Real.zero_rpow (by positivity [volumeExponent_pos] : (1 / volumeExponent) ≠ 0)]
      have : L = 0 := by simp [L,hzero]
      linarith
    let t := fisherWidth α t₀ θ
    have ht₀' : t₀ ≤ t := fisherWidth_ge_base hNonzero hα (by omega)
    have ht : 20 ≤ t := ht₀.trans ht₀'
    have htPos : 0 < t := by omega
    let _ : Fact (0 < t) := ⟨htPos⟩
    have hlarge : 480*t ≤ s := enough_columns_of_large_frequencyScale hNonzero hα hπ
      (by simpa only [L,u,r,R,Nat.cast_mul,Nat.cast_ofNat,s₀,T] using hBig)
    let cols := spacedStripColumns htPos hlarge
    let henv (b : GridBox R t) : AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t :=
      AnnularCandidate.exteriorEnvelope_of_simpleOuterFaceBoundary hFace
    let X := gridExploration hR henv
    let P := X.terminalPartition hR p
    have hPhase' := hPhase hNonzero hπ hR p hp hp' (H.shield t ht₀' hlarge)
      (fun z hz hzt => H.arm_upper z hz (by omega))
      (H.arm_lower (3*t) (by omega) (by omega))
    have hBound:=X.terminal_characteristic_le_wired hR p θ (η*L) hκ.le hPhase'
    have hArm : (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) ≤
        A * (4*(s : ℝ))^(-armExponent) := by
      simpa only [A,Nat.cast_mul,Nat.cast_ofNat] using innerArm_mass_le_of_originArm ht hlarge hK H.arm_upper
    have hBad₀ := measureReal_terminal_grid_badEvent_le_FISHER4 hs ht hlarge cols hSides p H.bk hc₀ hc₀₁
      H.blocker h₁.le h₂.le h₃.le hArm henv (H.strip t htPos ht₀' hlarge)
    have hWide : L/s₀ ≤ attachmentScale s t := by
      have hWidth := fisherWidth_mul_unit_le_ceiling (t₀ := t₀) hNonzero hα hπ
      have ht' : 0 < (t : ℝ) := by exact_mod_cast htPos
      have hT' : 0 < 1920*(t : ℝ) := by positivity
      unfold attachmentScale
      rw [le_div_iff₀ hT']
      have hLeft : L / s₀ * (1920*(t : ℝ)) = r * ((t : ℝ)*u) / T := by
        unfold L s₀
        field_simp
      rw [hLeft,div_le_iff₀ hT]
      have hW : (t : ℝ)*u ≤ T := hWidth
      have h := mul_le_mul_of_nonneg_left hW hr.le
      simpa only [r,R,Nat.cast_mul,Nat.cast_ofNat] using h
    have hCut : η*L ≤ (c₁*c₂*c₃/2)*attachmentScale s t := by
      have he : η*L = (c₁*c₂*c₃/2)*(L/s₀) := by unfold η; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hWide (by positivity)
    have hRate : c*L ≤ attachmentRate*(c₁*c₂*c₃)*attachmentScale s t := by
      have he : c*L = (attachmentRate*(c₁*c₂*c₃))*(L/s₀) := by unfold c; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hWide (mul_nonneg attachmentRate_pos.le (by positivity))
    have hBad : (siteLaw p).real (P.badEvent (η*L)) ≤ Cbad * r^(-armExponent) * Real.exp (-(γ*L)) := by
      refine ((measureReal_mono ?_).trans hBad₀).trans ?_
      · intro ω hw
        obtain ⟨i,hi⟩ := mem_iUnion.mp hw
        exact mem_iUnion.mpr ⟨⟨i.val,i.property.trans_le hCut⟩,hi⟩
      · have heR : 4*(s : ℝ) = r := by simp [r,R]
        rw [heR]
        change Cbad * r^(-armExponent) * Real.exp (-(attachmentRate*(c₁*c₂*c₃)*attachmentScale s t)) ≤ _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        exact neg_le_neg ((mul_le_mul_of_nonneg_right (min_le_left c (κ*η)) hL).trans hRate)
    have hGood : (siteLaw p).real (finiteShell (terminalShell clusterRadius r) clusterVolume) *
          Real.exp (-(κ*(η*L))) ≤ K * r^(-armExponent) * Real.exp (-(γ*L)) := by
      apply mul_le_mul hMass _ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      rw [← mul_assoc]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right c (κ*η)) hL)
    refine hBound.trans ((add_le_add hBad hGood).trans ?_)
    calc
      _ = ((K+Cbad)*r^(-armExponent))*Real.exp (-(γ*L)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hSmall : L ≤ s₀ := le_of_not_gt hBig
    refine hSmallBound.trans ?_
    have hγ : 0 < γ := reservoirRate_pos hκ hη hc
    have hFactor : Real.exp (γ*L) * Real.exp (-(γ*L)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = ((K * Real.exp (γ*L))*r^(-armExponent))*Real.exp (-(γ*L)) := by
        calc
          _ = (K * r^(-armExponent)) * (Real.exp (γ*L) * Real.exp (-(γ*L))) := by rw [hFactor,mul_one]
          _ = _ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply le_trans _ (le_max_right _ _)
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSmall hγ.le)) hK

/-- The literal untruncated finite-volume law on the last shell has the required
unit-lattice factor for every difference order, independent of the exterior mass. -/
theorem exists_actual_terminal_local_bound {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) (j:ℕ) :
    ∃ B ≥ 0, ∀ {s:ℕ}, 0<s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0:ℝ) 1, ε ≤ (p:ℝ) → ε ≤ 1-(p:ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ∀ n:ℕ, let r:ℝ:=(4*s:ℕ); |diff j (lastShellMass p r) n| ≤ B*r^(-(armExponent+volumeExponent*(1+(j:ℝ)))) := by
  obtain ⟨E,hE,γ,hγ,env⟩:=exists_actual_terminal_fourier ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ hFace
  let B:=fourierConstant volumeExponent γ j*E
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro s hs sides p plo phi H n r
  have hr:0<r:=by change (0:ℝ)<((4*s:ℕ):ℝ); exact_mod_cast (show 0<4*s by omega)
  have he:=env hs sides p plo phi H
  have ht:=terminalShell_measurable measurable_clusterRadius r
  have sum:Summable (fun l=>|lastShellMass p r l|):=by
    have nonneg (i:ℕ):0≤lastShellMass p r i:=measuredShellMass_nonneg _ _ _ _
    simpa only [abs_of_nonneg (nonneg _)] using (show Summable (lastShellMass p r) from measuredShellMass_summable ht measurable_clusterVolume)
  have b:=diff_le_of_shellFourier sum (mul_nonneg hE (by positivity)) hγ hr volumeExponent_pos he j n
  have powid: -armExponent-volumeExponent*((j+1:ℕ):ℝ)= -(armExponent+volumeExponent*(1+(j:ℝ))):=by push_cast; ring
  rw [←mul_assoc,mul_div_assoc,←Real.rpow_natCast (r^volumeExponent),←Real.rpow_mul hr.le,←Real.rpow_sub hr,powid] at b
  exact b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

#print axioms exists_actual_terminal_fourier
#print axioms exists_actual_terminal_local_bound
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23OrdinaryStripGeometry.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `db9fabd4fedcc7e198799f418efdc8d812f01a04f977dddacde38d5fa5900424`.

```lean
import KiwiLean.R404.TriangularRepresentativeStripRSW
import KiwiLean.R404.TriangularOrdinaryBK
import KiwiLean.R404.TriangularRectRSWWindow
import KiwiLean.R404.TriangularTerminalPhase
/-! Collapse the three different geometric inputs of the terminal Fourier
argument to two genuine strip bounds (one in each color). Annulus radii,
top-bottom orientation, and the 6:1 blocking board are literal lattice data. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
open RectangleCrossing RectPivotal Pivotal

theorem narrow_closed_circuit_fits (z:Site) (t:ℕ) : closedShortcutCircuit z (t/4) ⊆ closedCircuitRSWEvent z t := by
  rintro ω ⟨C,h⟩
  refine ⟨C.val,C.property.1,fun x hx=>⟨?_,(C.boundary_subset_box hx),h x hx⟩⟩
  exact (show t/8=(t/4)/2 by omega) ▸ C.boundary_lower hx

theorem blocking_rectangle_exact (s:ℕ) :
    closedVerticalCrossing s = R398.flipColors ⁻¹' verticalRect (s:ℤ) (-(3*(s:ℤ))) s (6*s) := by
  have box:axisRectangle (s:ℤ) (-(3*(s:ℤ))) s (6*s)=attachmentRectangle s:=by
    simp only [axisRectangle,attachmentRectangle,Nat.cast_mul,Nat.cast_ofNat]
    congr 2 <;> ring
  have upper:-(3*(s:ℤ))+((6*s:ℕ):ℤ)=3*(s:ℤ):=by push_cast; ring
  ext ω
  have sites:openSites (R398.flipColors ω)={z | ω z=false}:=by ext z; simp [openSites,R398.flipColors]
  change (∃x y:Site,x.2=3*(s:ℤ) ∧ y.2= -(3*(s:ℤ)) ∧ Walk ({z|ω z=false} ∩ attachmentRectangle s) x y) ↔
    ∃x y:Site,x.2= -(3*(s:ℤ)) ∧ y.2= -(3*(s:ℤ))+((6*s:ℕ):ℤ) ∧ Walk (openSites (R398.flipColors ω) ∩ axisRectangle (s:ℤ) (-(3*(s:ℤ))) s (6*s)) x y
  rw [upper,box,sites]
  exact ⟨fun ⟨x,y,hx,hy,w⟩=>⟨y,x,hy,hx,w.symm⟩,fun ⟨x,y,hx,hy,w⟩=>⟨y,x,hy,hx,w.symm⟩⟩

theorem closed_blocker_from_strip {s m J:ℕ} (hs:0<s) {p:Icc (0:ℝ) 1} {q:ℝ}
    (black:StripWindow (unitInterval.symm p) q m) (hm:1≤m) (aspect:6≤J) (room:6*s≤J*m) :
    q^(2*J+1)≤(siteLaw p).real (closedVerticalCrossing s):=by
  rw [blocking_rectangle_exact]
  rw [(measurePreserving_flipColors p).measureReal_preimage
    ((KiwiLean.R398.Arm.local_verticalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)).nullMeasurableSet]
  exact black.vertical hm _ _ (by omega) hs (Nat.mul_le_mul_right _ aspect) room

theorem fisher_from_true_strips {s t₀ m J:ℕ} {p:Icc (0:ℝ) 1} {K k q:ℝ}
    (upper:∀ L:ℕ,0<L→L≤4*s→(siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω}≤K*(L:ℝ)^(-armExponent))
    (lower:∀ L:ℕ,0<L→L≤4*s→k*(L:ℝ)^(-armExponent)≤(siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω})
    (red:StripWindow p q m) (black:StripWindow (unitInterval.symm p) q m)
    (hs:0<s) (hm:1≤m) (jbig:100≤J) (tbig:80≤t₀) (room:6*s≤J*m) :
    let a:=q^(2*J+1)
    FisherPublishedInputs s t₀ p K k (a^4) a (a^4) (a^4) a := by
  intro a
  apply FisherPublishedInputs.of_arm_shield_blocker_strip upper lower
  · intro t t₀t ts z
    have H:=black.open_circuit hm z (t:=t/4) (j:=J) (by omega) (by omega) (show 2*(t/4)≤J*m from (by omega : 2*(t/4)≤6*s).trans room)
    rw [←measureReal_closedCircuit p] at H
    exact H.trans (measureReal_mono (narrow_closed_circuit_fits z t))
  · exact closed_blocker_from_strip hs black hm (by omega) room
  · intro t ht t₀t ts T
    let r:=canonicalCrossing T
    let C:=spacedStripColumns ht ts
    apply preparedRSW_of_reservoirTests r ht ts C p
    intro i
    let W:=r.prepareStrip ht ts C i
    exact red.reservoirTests hm (by omega) jbig ((by omega : 22*t≤6*s).trans room) _ W.peak (gridCenter t W.grid.val) W.peak_column W.center_near

#print axioms blocking_rectangle_exact
#print axioms fisher_from_true_strips
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23FourierGeometry.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `cd0408c00c392dcfc93c9a0935054061c9cc9202565368e04c0f749eeb4bc8b8`.

```lean
import KiwiLean.R404.Dec23ActualTerminalShell
import KiwiLean.R404.Dec23BoundedRadius
import KiwiLean.R404.TriangularActualShellEq9
import KiwiLean.R404.TriangularWindowDyadic
import KiwiLean.R404.TriangularOutsideDyadic
/-! Close the actual window and reference Fourier estimates simultaneously from
ordinary finite-scale tests; no shell differences, Fourier observations,
limiting densities, or terminal volume positivity are hypotheses. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Classical Real
namespace KiwiLean.R404.Triangular
open RectangleCrossing

/-- Only primal finite-scale Bernoulli arm and spatial crossing tests; no size
probability appears. All bounds stop at the current reference radius. -/
def FisherGeometry (p:ℝ→Icc (0:ℝ) 1) : Prop :=
  ∃ K k c b d₁ d₂ d₃ ε:ℝ,0≤K ∧ 0<k ∧ 0<c ∧ 0<b ∧ b≤1 ∧ 0<d₁ ∧ 0<d₂ ∧ 0<d₃ ∧ 0<ε ∧
  ∀ᶠ R:ℝ in atTop, ε≤(p R:ℝ) ∧ ε≤1-(p R:ℝ) ∧ ∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤R→
    FisherPublishedInputs s 80 (p R) K k c b d₁ d₂ d₃

private theorem dyadic4 {k:ℕ} (hk:2≤k):∃s:ℕ,0<s ∧ (2:ℝ)^k=((4*s:ℕ):ℝ):=by
  refine ⟨2^(k-2),by positivity,?_⟩
  have E:k=2+(k-2):=by omega
  calc (2:ℝ)^k=2^(2+(k-2)):=congrArg (fun z:ℕ=>(2:ℝ)^z) E
       _=_:=by push_cast; rw [pow_add]; norm_num

theorem dyadic_lattice_laws_of_fisher (face:SimpleOuterFaceBoundary) (sides:∀s:ℕ,0<s→CrosscutTwoSides s)
    (p:ℝ→Icc (0:ℝ) 1) (geo:FisherGeometry p) (j:ℕ) (D:ℝ) (D0:0≤D) :
    ∃ C U:ℝ,0≤C ∧ 0≤U ∧ ∀ᶠ R:ℝ in atTop,∀N:ℕ,(2:ℝ)^N≤R→R<(2:ℝ)^(N+1)→∀n:ℕ,2≤n→
       (∀k<N,|diff j (shellMass (p R) ((2:ℝ)^k)) n|≤C*((2:ℝ)^k)^(-shellVolumePower j)*
          min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) ∧
       |diff j (lastShellMass (p R) ((2:ℝ)^N)) n|≤U*((2:ℝ)^N)^(-shellVolumePower j) := by
  obtain ⟨K,kA,c,b,d₁,d₂,d₃,ε,hK,hk,hc,hb,hb1,h₁,h₂,h₃,hε,event⟩:=geo
  obtain ⟨E,_,γ,_,shell⟩:=exists_actual_triangular_shell_eq9_from_published (t₀:=80) (by decide) hK hk hc hε hb hb1 h₁ h₂ h₃ face
  obtain ⟨U,hU,last⟩:=exists_actual_terminal_local_bound (t₀:=80) (by decide) hK hk hc hε hb hb1 h₁ h₂ h₃ face j
  let m:=⌈D*((j+2:ℕ):ℝ)⌉₊+1
  have big:D*((j+2:ℕ):ℝ)≤(m:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _))
  let C₀:=shellConstant j (fourierConstant volumeExponent γ j*E) (fourierConstant volumeExponent γ (j+1)*E) (localShellMomentConstant K m)
  obtain ⟨C₁,hC₁,one⟩:=fixed_small_radius_shell 1 (by norm_num) j D (shellVolumePower j)
  obtain ⟨C₂,_,two⟩:=fixed_small_radius_shell 2 (by norm_num) j D (shellVolumePower j)
  let C:=max C₁ (max C₂ C₀)
  refine ⟨C,U,hC₁.trans (le_max_left _ _),hU,?_⟩
  filter_upwards [event,eventually_ge_atTop (4:ℝ)] with R hR four N floorR next n nbig
  have NN:2≤N:=by
    by_contra! h
    have ep:(2:ℝ)^(N+1)≤2^2:=pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have replace (r V:ℝ) (hV:V≤C) (h:|diff j (shellMass (p R) r) n|≤V*r^(-shellVolumePower j)*min 1 ((r^volumeExponent/(n:ℝ))^D)) (r0:0<r):
      |diff j (shellMass (p R) r) n|≤C*r^(-shellVolumePower j)*min 1 ((r^volumeExponent/(n:ℝ))^D):=by
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV (by positivity)) (le_min zero_le_one (by positivity)))
  constructor
  · intro l less
    by_cases small:l<2
    · interval_cases l
      · rw [pow_zero]
        exact replace 1 C₁ (le_max_left _ _) (one _ _ (by omega)) (by norm_num)
      · rw [pow_one]
        exact replace 2 C₂ ((le_max_left _ _).trans (le_max_right _ _)) (two _ _ (by omega)) (by norm_num)
    · obtain ⟨s,sp,cast⟩:=dyadic4 (le_of_not_gt small)
      have bound:((4*s:ℕ):ℝ)≤R:=cast ▸ (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) less.le).trans floorR
      rw [cast]
      exact replace _ C₀ ((le_max_right _ _).trans (le_max_right _ _))
        (shell sp (sides _ sp) (p R) hR.1 hR.2.1 (hR.2.2 _ sp bound) j m n D (Nat.succ_pos _) (by omega) D0 big) (by positivity)
  · obtain ⟨s,sp,cast⟩:=dyadic4 NN
    rw [cast] at floorR ⊢
    exact last sp (sides _ sp) (p R) hR.1 hR.2.1 (hR.2.2 _ sp floorR) n

theorem exact_reference_fourier_of_geometry (face:SimpleOuterFaceBoundary) (sides:∀s:ℕ,0<s→CrosscutTwoSides s)
    (geo:∀s:ℝ,s=1∨s= -1→FisherGeometry (nearCriticalProbability s)) : ReferenceFourierInputs :=
  fun s ss j D D0=>dyadic_lattice_laws_of_fisher face sides _ (geo s ss) j D D0

theorem exact_window_shells_of_geometry (face:SimpleOuterFaceBoundary) (sides:∀s:ℕ,0<s→CrosscutTwoSides s)
    {lam:ℝ} (P:NearCriticalSpatialPath lam) (geo:FisherGeometry P.p) : HasWindowShellEstimates P := by
  intro j
  let D:ℝ:=(j:ℝ)+3
  have good:0≤D:=by unfold D; positivity
  obtain ⟨C,U,hC,hU,rest⟩:=dyadic_lattice_laws_of_fisher face sides P.p geo j D good
  refine ⟨D,C,U,good,hC,hU,?_,rest⟩
  dsimp only [D,volumeExponent,armExponent]
  ring_nf
  norm_num

#print axioms dyadic_lattice_laws_of_fisher
#print axioms exact_reference_fourier_of_geometry
#print axioms exact_window_shells_of_geometry
end KiwiLean.R404.Triangular
```

### `KiwiLean/R404/Dec23CriticalLocalUpper.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `fc4064f982bc63c2937d6ac71e78f8e038eef1a9d05784c1bd9d9cf517782af3`.

```lean
import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.Dec23FourierGeometry
import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R404.TriangularCardinalityProfiles
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R398.GlobalLowest

/-! The critical lattice-local Fisher upper bound at every forward-difference
order. We derive it from just the published-and-formalized R398 disk
prefactor, not the GPS near-critical limit, percolation-arm stability,
convergence of mass functions, positive-record tests, or any critical
cluster-volume tail law. See optional native adapter for zero assumptions. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm RectPivotal

private def criticalPath : NearCriticalSpatialPath 0 where
  p _ := critical
  parameter _ := 0
  parameter_limit := tendsto_const_nhds
  parameter_eq := Filter.Eventually.of_forall (fun _ => by simp [critical])

theorem critical_fisher_geometry {c : ℝ} (hc : 0<c)
    (lim : Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 c)) :
    FisherGeometry (fun _ => critical) := by
  obtain ⟨K,k,hK,hk,arm⟩ := critical_box_arms_from_disk_limit hc lim
  obtain ⟨q,rsw⟩ := critical_stripRSW
  have pq : 0<q := rsw.pos
  have q1 : q≤1 := (rsw.lower 1 (by decide)).trans measureReal_le_one
  have strip (m : ℕ) : StripWindow critical q m := by
    refine ⟨pq,fun n hn _ => ?_⟩
    rw [←exact_stripCross]
    exact rsw.lower n hn
  have flip : unitInterval.symm critical = critical := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    norm_num [critical]
  let a := q^((2*100+1):ℕ)
  have ap : 0<a := pow_pos pq _
  have a1 : a≤1 := pow_le_one₀ pq.le q1
  refine ⟨K,k,a^4,a,a^4,a^4,a,1/4,hK.le,hk,by positivity,ap,a1,by positivity,by positivity,ap,by norm_num,?_⟩
  apply Filter.Eventually.of_forall
  intro _R
  refine ⟨by norm_num [critical],by norm_num [critical],?_⟩
  intro s hs _
  exact fisher_from_true_strips (fun L hL _ => (arm _ hL).2) (fun L hL _ => (arm _ hL).1)
    (strip (6*s)) (flip.symm ▸ strip (6*s)) hs (by omega) (by decide : 100≤100) (by decide) (by omega)

theorem critical_local_difference_upper_from_disk {c : ℝ} (hc : 0<c)
    (lim : Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 c)) (j : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ n:ℕ in atTop,
      (n:ℝ)^(1+5/91+(j:ℝ))*|diff j (fullVolumeMass critical) n| ≤ B := by
  have sides : ∀ s : ℕ, 0<s → CrosscutTwoSides s := fun _ hs r =>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  have tails := exact_window_shells_of_geometry simpleOuterFaceBoundary sides criticalPath
    (critical_fisher_geometry hc lim)
  obtain ⟨B,hB,large⟩ := hasWindowEq10_of_shellEstimates (a:=1) (b:=1) zero_lt_one criticalPath tails j
  refine ⟨B,hB,?_⟩
  filter_upwards [tendsto_cardinalityScale.eventually large,eventually_gt_atTop (0:ℕ)] with n H hn
  have card : (cardinalityScale n)^volumeExponent = n := by
    unfold cardinalityScale
    rw [←Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ (by norm_num [volumeExponent]),Real.rpow_one]
  have first : ⌊(cardinalityScale n)^volumeExponent*(1:ℝ)⌋₊=n := by rw [card,mul_one,Nat.floor_natCast]
  have bd := H n first.le (by rw [first]; omega)
  change |(cardinalityScale n)^(armExponent+volumeExponent*(1+(j:ℝ)))*diff j (fullVolumeMass critical) n| ≤ B at bd
  rw [cardinalityScale,←Real.rpow_mul (Nat.cast_nonneg _),abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at bd
  convert bd using 3 <;> norm_num [volumeExponent,armExponent] <;> ring

#print axioms critical_fisher_geometry
#print axioms critical_local_difference_upper_from_disk
end KiwiLean.R404.Triangular
```

### `optional/r404/KiwiLean/R404/Dec23CriticalExactUpper.lean`

*SOURCE ONLY: not verified in this checkpoint*; SHA-256 `3661e496e70f1f239b0a66b284909a7e724509a410feae7ac922a7fadde55ebc`.

```lean
import KiwiLean.R404.Dec23CriticalLocalUpper
import KiwiLean.R398.SharpOneArm
/-! Unconditioned point probability, exact lattice normalization.
This is an upper bound only, not Stauffer's limit or a positivity claim. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem critical_local_difference_upper (j : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ n:ℕ in atTop,
      (n:ℝ)^(1+5/91+(j:ℝ))*|diff j (fullVolumeMass critical) n| ≤ B := by
  obtain ⟨η,c,d,hη,hc,_,_,disk,_⟩ := KiwiLean.R398.sharpOneArm
  exact critical_local_difference_upper_from_disk hc (disk.limit (lt_min hη zero_lt_one)) j

theorem critical_cluster_number_per_site_upper :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ n:ℕ in atTop,
      (n:ℝ)^(187/91:ℝ) * (fullVolumeMass critical n / n) ≤ B := by
  obtain ⟨B,hB,H⟩ := critical_local_difference_upper 0
  refine ⟨B,hB,?_⟩
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with n bound hn
  rw [scaled_clusterNumber_eq critical n hn,scaledCardinalityDiff,sizeExponent_eq]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans bound

#print axioms critical_local_difference_upper
#print axioms critical_cluster_number_per_site_upper
end KiwiLean.R404.Triangular
```

## Manifest

```json
[
  {
    "path": "KiwiLean/R404/Dec23EuclideanMaxRadius.lean",
    "source_sha256": "7d08020fa391ee994082deac65f91766b8ecfea9b626dc5b1399c86bdd693f70",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "KiwiLean/R404/TriangularPivotalScales.lean",
    "source_sha256": "2070fb898860079f38f8b9083c787fa2301cd84de2ab02ed167a0cb540a35681",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "KiwiLean/R404/TriangularEuclideanShortcut.lean",
    "source_sha256": "6272d7c02dfbb03617351ce16a61087db2fd5501f6aa4115cb908b6d3a8477fb",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "KiwiLean/R404/Dec23CriticalMaxArm.lean",
    "source_sha256": "6881719ea3f454204e7a1ba78cb0b79798372361590a3035fa9cd5adcf717934",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "KiwiLean/R404/Dec23BoundedRadius.lean",
    "source_sha256": "b230c5b0a2b1f2efb9e8a9da5401fd1fc3de161a135231d7251bc7b61167073d",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "KiwiLean/R404/Dec23TerminalIntegral.lean",
    "source_sha256": "aebc4fac0678e71d7ac2fb629d8492dd7ad5ee65d86b5734ee0af6855f6f1e12",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "KiwiLean/R404/Dec23ActualTerminalShell.lean",
    "source_sha256": "904b4482a75dc418574e1e66ecf10a22be64c7e357d32451841b91cc8be3b5b4",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "KiwiLean/R404/Dec23OrdinaryStripGeometry.lean",
    "source_sha256": "db9fabd4fedcc7e198799f418efdc8d812f01a04f977dddacde38d5fa5900424",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "KiwiLean/R404/Dec23FourierGeometry.lean",
    "source_sha256": "cd0408c00c392dcfc93c9a0935054061c9cc9202565368e04c0f749eeb4bc8b8",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "KiwiLean/R404/Dec23CriticalLocalUpper.lean",
    "source_sha256": "fc4064f982bc63c2937d6ac71e78f8e038eef1a9d05784c1bd9d9cf517782af3",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  },
  {
    "path": "optional/r404/KiwiLean/R404/Dec23CriticalExactUpper.lean",
    "source_sha256": "3661e496e70f1f239b0a66b284909a7e724509a410feae7ac922a7fadde55ebc",
    "status": "SOURCE ONLY: not verified in this checkpoint"
  }
]
```

