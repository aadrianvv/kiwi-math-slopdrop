import KiwiLean.R404.CutoffPairPrice

/-! # Summing the activations over an arbitrary observation frame -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal
open Set MeasureTheory Filter KiwiLean.R398.Arm ArmMenger Switch Shore GPSMarks Real
open scoped Classical Topology

def neighbors (i : Site) (r : ℕ) := (finite_boxAround i r).toFinset.erase i

def collision (F : Finset Site) (r t : ℕ) : Set (Config × Config) :=
  ⋃ i ∈ F, ⋃ j ∈ neighbors i r, pairFired i j t

theorem mem_collision {i j : Site} {F : Finset Site} {r t : ℕ}
    (hi : i ∈ F) (ne : i ≠ j) (near : latticeDist i j ≤ r) :
    pairFired i j t ⊆ collision F r t := by
  intro p h
  have mem : j ∈ neighbors i r := Finset.mem_erase.mpr
    ⟨ne.symm,(Set.Finite.mem_toFinset _).mpr near⟩
  exact mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,mem,h⟩⟩

theorem measurable_collision (F : Finset Site) (r t : ℕ) :
    MeasurableSet (collision F r t) := by
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.iUnion
  intro _
  have act (z : Site) : MeasurableSet {u : Config | u z = true} :=
    (measurable_pi_apply z) (measurableSet_singleton _)
  exact ((important_meas i t).inter (important_meas j t)).prod ((act i).inter (act j))

def collisionCost (K : ℝ) := pairPrice K * radialBudget (5/4)

theorem collisionCost_pos {K : ℝ} (k1 : 1 ≤ K) : 0 < collisionCost K := by
  have kp := zero_lt_one.trans_le k1
  have pos := dyadicCountConstant_pos (by norm_num : (5/4:ℝ) < 2)
  unfold collisionCost pairPrice radialBudget
  positivity

theorem collision_bound {K : ℝ} (k1 : 1 ≤ K) (frozen : FrozenOrder K)
    (F : Finset Site) {r t : ℕ} (rp : 1 ≤ r) (room : 4*r < t) (q : Bias) :
    ((siteLaw half).prod (siteLaw q)).real (collision F r t) ≤
      (F.card:ℝ) * (q:ℝ)^2 * collisionCost K * (t:ℝ)^(-(5/4:ℝ)) * (r:ℝ)^(3/4:ℝ) := by
  let μ := (siteLaw half).prod (siteLaw q)
  let A := (q:ℝ)^2 * pairPrice K * (t:ℝ)^(-(5/4:ℝ))
  have kp := zero_lt_one.trans_le k1
  have ap : 0 ≤ A := by unfold A pairPrice;positivity
  have row (i : Site) :
      μ.real (⋃ j ∈ neighbors i r, pairFired i j t) ≤ A*(radialBudget (5/4)*(r:ℝ)^(3/4:ℝ)) := by
    have incl : (neighbors i r : Set Site) ⊆ boxAround i r := fun _ h =>
      (Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp h).2
    have bound := radial_weight_sum _ _ rp incl (e:=5/4) (by norm_num) (by norm_num)
    rw [show (2-5/4:ℝ)=3/4 by norm_num] at bound
    refine (measureReal_biUnion_finset_le ..).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left bound ap)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j h
    have near : latticeDist i j ≤ r := incl h
    exact pair_order k1 frozen q (Finset.mem_erase.mp h).1.symm (by omega)
  refine ((measureReal_biUnion_finset_le ..).trans (Finset.sum_le_sum (fun i _ => row i))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold collisionCost A
  ring

#print axioms collision_bound
end KiwiLean.R404.Triangular.GPSLocal
