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

theorem euclideanRadius_le_two_siteRadius (s : Site) :
    euclideanRadius s≤2*(siteRadius s:ℝ) := by
  let a : ℝ := s.1
  let b : ℝ := s.2
  let D : ℝ := siteRadius s
  have nc (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using
      congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs n)
  have bd₀ : |a|≤D := by
    change |(s.1:ℝ)| ≤ ((max s.1.natAbs s.2.natAbs : ℕ):ℝ)
    rw [← nc]
    exact_mod_cast (le_max_left s.1.natAbs s.2.natAbs)
  have bd₁ : |b|≤D := by
    change |(s.2:ℝ)| ≤ ((max s.1.natAbs s.2.natAbs : ℕ):ℝ)
    rw [← nc]
    exact_mod_cast (le_max_right s.1.natAbs s.2.natAbs)
  have d0 : 0≤D := (abs_nonneg a).trans bd₀
  have s₀ : a^2≤D^2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) bd₀ _
  have s₁ : b^2≤D^2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) bd₁ _
  have cross : a*b≤D*D := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul bd₀ bd₁ (abs_nonneg _) d0)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have eq : euclideanRadius s^2 = a^2+a*b+b^2 := euclideanRadius_sq s
  change euclideanRadius s^2≤(2*D)^2
  nlinarith only [eq,s₀,s₁,cross,sq_nonneg D]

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

