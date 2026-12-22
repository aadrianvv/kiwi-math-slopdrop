import KiwiLean.S0007.EdgeUpdate
import KiwiLean.S0001.HittingSeries
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Exact bridge from the random-target (Kemeny) constant of a finite
non-lazy simple random walk to the degree-weighted resistance sum. Hitting
times are realized as sums of actual killed-transition survival probabilities,
not merely required to obey a first-step recurrence. -/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (N : Network V)

lemma degreeMass_nonneg (i : V) : 0 ≤ degreeMass N i :=
  Finset.sum_nonneg fun j _ ↦ N.nonneg i j

lemma degreeMass_pos [Nontrivial V] (i : V) : 0 < degreeMass N i := by
  obtain ⟨j, hj⟩ := exists_ne i
  have hp : ({i} : Finset V) ≠ univ := by
    intro he
    have hm : j ∈ ({i} : Finset V) := he ▸ mem_univ j
    exact hj (Finset.mem_singleton.mp hm)
  obtain ⟨u, hu, z, _, hz⟩ := N.connected {i} (by simp) hp
  have hi := Finset.mem_singleton.mp hu
  subst u
  exact Finset.sum_pos' (fun j _ ↦ N.nonneg _ _) ⟨z, mem_univ _, hz⟩

def volume : ℝ := weightMass (degreeMass N)

lemma volume_pos [Nontrivial V] : 0 < volume N :=
  Finset.sum_pos (fun i _ ↦ degreeMass_pos N i) univ_nonempty

/-- Target-first convention: `hit N y x` is the mean time from x to y. -/
def hit (y : V) : V → ℝ := Classical.choose
  (Poisson.exists_unique_dirichlet N.c (degreeMass N) y N.nonneg N.connected
    (degreeMass_nonneg N)).exists

lemma hit_spec (t : V) :
    (∀ i, 0 ≤ hit N t i) ∧ hit N t t = 0 ∧
      ∀ i ≠ t, Cut.fullL N.c (hit N t) i = degreeMass N i :=
  Classical.choose_spec (Poisson.exists_unique_dirichlet N.c (degreeMass N) t
    N.nonneg N.connected (degreeMass_nonneg N)).exists

@[simp] lemma hit_ground (t : V) : hit N t t = 0 := (hit_spec N t).2.1

def transition (i j : V) : ℝ := N.c i j / degreeMass N i

lemma transition_stochastic [Nontrivial V] (i : V) : (∑ j, transition N i j) = 1 := by
  simp only [transition, ← Finset.sum_div]
  exact div_self (degreeMass_pos N i).ne'

lemma stationary_transition [Nontrivial V] (j : V) :
    (∑ i, degreeMass N i / volume N * transition N i j) = degreeMass N j / volume N := by
  have h (i : V) : degreeMass N i / volume N * transition N i j = N.c j i/volume N := by
    unfold transition
    rw [N.symm i j]
    field_simp [(degreeMass_pos N i).ne', (volume_pos N).ne']
  simp_rw [h, ← Finset.sum_div]
  rfl

lemma hit_laplacian (t i : V) :
    Cut.fullL N.c (hit N t) i = degreeMass N i - volume N * Cut.cutDelta t i := by
  have hoff (j : V) (hj : j ≠ t) :
      Cut.fullL N.c (hit N t) j = degreeMass N j - volume N * Cut.cutDelta t j := by
    simpa [Cut.cutDelta, hj] using (hit_spec N t).2.2 j hj
  by_cases hi : i = t
  · subst i
    have hz := Cut.fullL_sum_zero N.c (balanced N) (hit N t)
    have hz' : (∑ j, (degreeMass N j - volume N * Cut.cutDelta t j)) = 0 := by
      simp [Finset.sum_sub_distrib, Cut.cutDelta, mul_ite, volume, weightMass]
    rw [← Finset.sum_erase_add univ _ (mem_univ t)] at hz hz'
    have hsub :
        (∑ j ∈ univ.erase t, Cut.fullL N.c (hit N t) j) =
        ∑ j ∈ univ.erase t, (degreeMass N j - volume N * Cut.cutDelta t j) :=
      Finset.sum_congr rfl fun j hj ↦ hoff j (Finset.ne_of_mem_erase hj)
    linarith
  · exact hoff i hi

lemma hit_first_step [Nontrivial V] (t : V) :
    hit N t = HittingSeries.alive t + HittingSeries.step (transition N) t (hit N t) := by
  ext i
  by_cases hi : i = t
  · subst i; simp [HittingSeries.alive, HittingSeries.step_apply]
  · have he := (hit_spec N t).2.2 i hi
    simp only [Cut.fullL, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at he
    change degreeMass N i * hit N t i - (∑ j, N.c i j * hit N t j) = degreeMass N i at he
    simp only [Pi.add_apply, HittingSeries.alive, HittingSeries.step_apply, hi, ite_false]
    unfold transition
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp [(degreeMass_pos N i).ne']
    linarith only [he]

/-- At every start the mean is the sum of the probabilities of survival
past step n for the discrete-time walk with transition c(i,j)/d(i). -/
theorem hit_is_survival_sum [Nontrivial V] (t i : V) :
    HasSum (fun n ↦ HittingSeries.evolve (HittingSeries.step (transition N) t)
      n (HittingSeries.alive t) i) (hit N t i) := by
  let H := ∑ j, hit N t j
  apply HittingSeries.survival_series_eq _ _ _ H
  · exact fun a b ↦ div_nonneg (N.nonneg _ _) (degreeMass_nonneg N _)
  · exact (hit_spec N t).1
  · intro j
    by_cases hj : j = t
    · subst j; simp [HittingSeries.alive]
    · simp [HittingSeries.alive, hj]
      exact Finset.single_le_sum (fun k _ ↦ (hit_spec N t).1 k) (mem_univ j)
  · exact hit_first_step N t

/-- Tetali's potential-difference identity in unit-current form. -/
lemma hit_diff (x y t : V) :
    hit N t x - hit N t y = (∑ z, degreeMass N z * voltage N x y z) -
      volume N * voltage N x y t := by
  rw [← voltage_pair N (hit N t) x y]
  simp_rw [hit_laplacian, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
  · simp [Cut.cutDelta, mul_ite]
    ring

/-- The nonlazy commute time is total degree times effective resistance. -/
theorem commute (x y : V) : hit N y x + hit N x y = volume N * resistance N x y := by
  have h1 := hit_diff N x y x
  have h2 := hit_diff N x y y
  simp only [hit_ground, voltage_ground, mul_zero, sub_zero, zero_sub] at h1 h2
  unfold resistance
  linarith only [h1,h2]

def randomTarget (x : V) : ℝ := (∑ t, degreeMass N t * hit N t x) / volume N

theorem randomTarget_independent (x y : V) : randomTarget N x = randomTarget N y := by
  have hw (t : V) : degreeMass N t * (hit N t x-hit N t y) =
      degreeMass N t * (∑ z, degreeMass N z * voltage N x y z) -
      volume N * (degreeMass N t * voltage N x y t) := by
    rw [hit_diff]; ring
  have he := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun t _ ↦ hw t)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at he
  change _ = volume N * _ - volume N * _ at he
  unfold randomTarget
  congr 1
  linarith

/-- Exact normalization used by the barbell theorem: total degree times
the weighted resistance sum gives twice the double weighted hitting sum. -/
lemma double_hit_sum :
    2 * (∑ i, ∑ j, degreeMass N i * degreeMass N j * hit N j i) =
      volume N * weightSum (degreeMass N) (degreeMass N) (resistance N) := by
  let d := degreeMass N
  have hswap : (∑ i, ∑ j, d i*d j*hit N i j) = ∑ i, ∑ j, d i*d j*hit N j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hp (i j : V) : d i*d j*hit N j i + d i*d j*hit N i j =
      volume N * (d i*d j*resistance N i j) := by
    rw [← mul_add, commute]
    ring
  unfold weightSum
  change 2*(∑ i, ∑ j, d i*d j*hit N j i) = _
  rw [two_mul, ← hswap]
  conv_lhs => lhs; rw [hswap]
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hp i j

/-- Formula for every start, not only after averaging over starts. -/
theorem kemeny_eq_weighted_resistance [Nontrivial V] (x : V) :
    randomTarget N x = weightedK (degreeMass N) (resistance N) := by
  let d := degreeMass N
  have h (i : V) : (∑ j, d j*hit N j i) = randomTarget N x * volume N := by
    rw [← randomTarget_independent N i x]
    unfold randomTarget
    field_simp [(volume_pos N).ne']
    rfl
  have hs : (∑ i, ∑ j, d i*d j*hit N j i) =
      volume N * (randomTarget N x * volume N) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, h, ← Finset.sum_mul]
    rfl
  have he := double_hit_sum N
  change 2 * (∑ i, ∑ j, d i*d j*hit N j i) = _ at he
  rw [hs] at he
  have hm := (volume_pos N).ne'
  change randomTarget N x = (weightSum d d (resistance N)/2)/volume N
  apply (eq_div_iff hm).2
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).2
  exact mul_left_cancel₀ hm (by linarith only [he])

/-- An ordinary connected simple graph has unit conductances exactly on edges. -/
def ofGraph (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) : Network V where
  c i j := if G.Adj i j then 1 else 0
  nonneg i j := by split <;> norm_num
  symm i j := by by_cases h : G.Adj i j <;> simp [h, G.adj_comm j i]
  connected := by
    apply Cut.pathIrreducible_cut
    intro i j
    have h := (G.reachable_iff_reflTransGen i j).mp (hG i j)
    have hm : G.Adj ≤ (fun a b ↦ 0 < (if G.Adj a b then (1:ℝ) else 0)) :=
      fun a b hab ↦ by simp [hab]
    exact Relation.ReflTransGen.mono hm i j h

end KiwiLean.S0007.Electrical
#print axioms KiwiLean.S0007.Electrical.kemeny_eq_weighted_resistance
#print axioms KiwiLean.S0007.Electrical.hit_is_survival_sum
