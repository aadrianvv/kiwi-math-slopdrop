import KiwiLean.R404.Dec24ShapeCappedAtom
import KiwiLean.R404.TriangularDyadicDecomposition
import Mathlib.Probability.ConditionalProbability

/-! R404 / K1613, §4 exact-mass recovery. The input coarse tail is for
the actual unconditioned population of clusters in a whole capped mass
window, not an already conditioned tail. It and the first finite
difference of the radius-restricted mass law give the exact conditional
inequality, uniformly at every integer with a full interpolation window. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical ProbabilityTheory BigOperators
namespace KiwiLean.R404.Triangular

def exactRadiusMass (p : Set.Icc (0:ℝ) 1) (s : ℝ≥0∞) (n : ℕ) : ℝ :=
  (siteLaw p).real ({ω : Config | clusterVolume ω = (n:ℕ∞)} ∩ {ω | s ≤ clusterRadius ω})

theorem radius_window_atom (p : Set.Icc (0:ℝ) 1) (s : ℝ≥0∞) (n M : ℕ)
    {G Y : ℝ} (g : 0 < G)
    (grad : ∀ k < M, |exactRadiusMass p s (n+k+1)-exactRadiusMass p s (n+k)| ≤ G)
    (room : exactRadiusMass p s n ≤ 2*G*M)
    (tail : (siteLaw p).real {ω | s ≤ clusterRadius ω ∧
       (n:ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≤ ((n+M:ℕ):ℕ∞)} ≤ Y) :
    (exactRadiusMass p s n)^2 ≤ 4*G*Y := by
  let μ := siteLaw p
  let E (j : ℕ) := {ω : Config | clusterVolume ω = ((n+j:ℕ):ℕ∞)} ∩ {ω | s ≤ clusterRadius ω}
  have me (j : ℕ) : MeasurableSet (E j) :=
    ((measurableSet_singleton ((n+j:ℕ):ℕ∞)).preimage measurable_clusterVolume).inter
      (measurableSet_le measurable_const measurable_clusterRadius)
  have pd : Set.PairwiseDisjoint (↑(Finset.range (M+1))) E := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    have e : ((n+i:ℕ):ℕ∞) = ((n+j:ℕ):ℕ∞) := hi.1.symm.trans hj.1
    have e' : n+i = n+j := by exact_mod_cast e
    omega
  have sub : (⋃ j ∈ Finset.range (M+1), E j) ⊆ {ω | s ≤ clusterRadius ω ∧
       (n:ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≤ ((n+M:ℕ):ℕ∞)} := by
    intro ω h
    obtain ⟨j,hj,hω⟩ := Set.mem_iUnion₂.mp h
    have jM : j ≤ M := by have := Finset.mem_range.mp hj; omega
    refine ⟨hω.2,?_,?_⟩
    · rw [show clusterVolume ω = ((n+j:ℕ):ℕ∞) from hω.1]
      exact_mod_cast Nat.le_add_right n j
    · rw [show clusterVolume ω = ((n+j:ℕ):ℕ∞) from hω.1]
      exact_mod_cast Nat.add_le_add_left jM n
  apply Shape.capped_atom_square (u := exactRadiusMass p s) (fun _ => measureReal_nonneg) g n M grad room
  change ∑ j ∈ Finset.range (M+1), μ.real (E j) ≤ Y
  rw [← measureReal_biUnion_finset (μ := μ) pd (fun j _ => me j)]
  exact (measureReal_mono sub).trans tail

/-- Literal probability under conditioning on V=n. A scalar *lower*
bound is needed for division, not an assumed spatial local limit. -/
theorem conditional_radius_of_capped (p : Set.Icc (0:ℝ) 1) (s : ℝ≥0∞) (n M : ℕ)
    {G Y L : ℝ} (g : 0 < G) (l : 0 < L)
    (mass : L ≤ fullVolumeMass p n)
    (grad : ∀ k < M, |exactRadiusMass p s (n+k+1)-exactRadiusMass p s (n+k)| ≤ G)
    (room : exactRadiusMass p s n ≤ 2*G*M)
    (tail : (siteLaw p).real {ω | s ≤ clusterRadius ω ∧
       (n:ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≤ ((n+M:ℕ):ℕ∞)} ≤ Y) :
    ((siteLaw p)[| {ω | clusterVolume ω = (n:ℕ∞)}]).real {ω | s ≤ clusterRadius ω}
      ≤ Real.sqrt (4*G*Y)/L := by
  have sq := radius_window_atom p s n M g grad room tail
  have hp : 0 < fullVolumeMass p n := l.trans_le mass
  have root : exactRadiusMass p s n ≤ Real.sqrt (4*G*Y) := by
    simpa only [Real.sqrt_sq (show 0 ≤ exactRadiusMass p s n from measureReal_nonneg)] using Real.sqrt_le_sqrt sq
  have hm : MeasurableSet {ω | clusterVolume ω = (n:ℕ∞)} :=
    (measurableSet_singleton (n:ℕ∞)).preimage measurable_clusterVolume
  rw [measureReal_def,cond_apply hm (siteLaw p) _, ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (fullVolumeMass p n)⁻¹ * exactRadiusMass p s n ≤ _
  rw [mul_comm,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right root hp.le).trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) l mass)

#print axioms radius_window_atom
#print axioms conditional_radius_of_capped
end KiwiLean.R404.Triangular
