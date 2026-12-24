import KiwiLean.S0007.KemenyWalk
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! The two-edge parallel bound and an exact short-edge forcing criterion
for ordinary connected simple graphs. This is the electrical heart of §2:
a missing edge with enough common neighbours and endpoint gain strictly
increases the genuine random-target constant, not just a matrix proxy. -/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cross_energy (F : V → V → ℝ) (hf : ∀ i j, 0 ≤ F i j)
    (hs : ∀ i j, F i j = F j i) (B : Finset V) :
    2 * (∑ i ∈ Bᶜ, ∑ j ∈ B, F i j) ≤ ∑ i, ∑ j, F i j := by
  have ha : (∑ i ∈ B, ∑ j ∈ Bᶜ, F i j) ≤ ∑ i ∈ B, ∑ j, F i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ ↦ hf _ _)
  have hb : (∑ i ∈ Bᶜ, ∑ j ∈ B, F i j) ≤ ∑ i ∈ Bᶜ, ∑ j, F i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ ↦ hf _ _)
  have he : (∑ i ∈ B, ∑ j ∈ Bᶜ, F i j) = ∑ i ∈ Bᶜ, ∑ j ∈ B, F i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hs j i
  have split := Finset.sum_add_sum_compl B (fun i ↦ ∑ j, F i j)
  linarith

/-- Each common intermediary connected to both terminals by bonds of
conductance at least 1 supplies a parallel path of resistance at most 2. -/
theorem common_neighbor_resistance (N : Network V) (x y : V) (hxy : x ≠ y)
    (B : Finset V) (hx : x ∉ B) (hy : y ∉ B)
    (hxc : ∀ j ∈ B, 1 ≤ N.c x j) (hyc : ∀ j ∈ B, 1 ≤ N.c y j) :
    (B.card : ℝ) * resistance N x y ≤ 2 := by
  let v := voltage N x y
  let F := fun i j ↦ N.c i j*(v i-v j)^2
  have hf (i j : V) : 0 ≤ F i j := mul_nonneg (N.nonneg _ _) (sq_nonneg _)
  have hsym (i j : V) : F i j = F j i := by
    dsimp [F]; rw [N.symm i j]; ring
  have htot : (∑ i, ∑ j, F i j) = 2*resistance N x y := by
    have e := Cut.fullL_energy N.c N.symm v
    have p := voltage_pair N v x y
    change (∑ i, v i * Cut.fullL N.c v i) = (∑ i, ∑ j, F i j)/2 at e
    change (∑ i, v i * Cut.fullL N.c v i) = resistance N x y - voltage N x y y at p
    rw [voltage_ground, sub_zero] at p
    linarith
  have hb : ({x,y} : Finset V) ⊆ Bᶜ := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> simpa
  have hbase :
      (∑ j ∈ B, (F x j+F y j)) ≤ ∑ i ∈ Bᶜ, ∑ j ∈ B, F i j := by
    calc
      _ = ∑ i ∈ ({x,y}:Finset V), ∑ j ∈ B, F i j := by
        simp [hxy, Finset.sum_add_distrib]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hb
        (fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hf i j)
  have pair (j : V) (hj : j ∈ B) :
      (resistance N x y)^2 ≤ 2*(F x j + F y j) := by
    have h1 := mul_le_mul_of_nonneg_right (hxc j hj) (sq_nonneg (v x-v j))
    have h2 := mul_le_mul_of_nonneg_right (hyc j hj) (sq_nonneg (v y-v j))
    have hvx : v x = resistance N x y := rfl
    have hvy : v y = 0 := voltage_ground N x y
    dsimp only [F]
    rw [hvx] at h1
    rw [hvy] at h2
    rw [hvx,hvy]
    nlinarith only [h1,h2,sq_nonneg (resistance N x y-2*v j)]
  have he := cross_energy F hf hsym B
  rw [htot] at he
  have hs := Finset.sum_le_sum pair
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hr := resistance_nonneg N x y
  by_contra! hbad
  have hp : 0 < resistance N x y := by
    by_contra! h
    have hz := le_antisymm h hr
    rw [hz] at hbad
    linarith
  nlinarith only [he, hbase, hs,
    mul_pos (sub_pos.mpr hbad) hp]

private lemma network_ext {A B : Network V} (h : A.c = B.c) : A = B := by
  cases A; cases B; congr

theorem graph_addUnit (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (x y : V) (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    ofGraph (G ⊔ SimpleGraph.edge x y) (hG.mono le_sup_left) =
      addUnit (ofGraph G hG) x y := by
  apply network_ext
  funext i j
  change (if (G ⊔ SimpleGraph.edge x y).Adj i j then (1:ℝ) else 0) =
    (if G.Adj i j then 1 else 0) + Cut.cutDelta x i * Cut.cutDelta y j +
      Cut.cutDelta y i * Cut.cutDelta x j
  have hnx : ¬ G.Adj y x := fun h ↦ hn h.symm
  by_cases ix : i = x <;> by_cases iy : i = y <;>
    by_cases jx : j = x <;> by_cases jy : j = y <;>
    simp_all [SimpleGraph.sup_adj, SimpleGraph.edge_adj, Cut.cutDelta]

/-- A quantitative sufficient condition (with no asymptotic notation)
for excluding a missing edge at a maximizer. `B` may be any common
neighbour set and is not required to be the entire common neighbourhood. -/
theorem profitable_common_neighbors [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (x y : V) (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (B : Finset V) (hb : B.Nonempty)
    (hx : ∀ j ∈ B, G.Adj x j) (hy : ∀ j ∈ B, G.Adj y j)
    (i : V)
    (hgain : let N := ofGraph G hG
      let S := fromPoint (degreeMass N) (resistance N)
      2 * (volume N + 2)^2 < (B.card:ℝ)^2 *
        (S x + S y + resistance N x y - 2*randomTarget N i)) :
    randomTarget (ofGraph G hG) i <
    randomTarget (ofGraph (G ⊔ SimpleGraph.edge x y) (hG.mono le_sup_left)) i := by
  let N := ofGraph G hG
  let M := volume N+2
  let S := fromPoint (degreeMass N) (resistance N)
  let A := S x+S y+resistance N x y-2*randomTarget N i
  let k := (B.card:ℝ)
  let r := resistance N x y
  have hr := resistance_nonneg N x y
  have hk : 0 < k := by dsimp only [k]; exact_mod_cast Finset.card_pos.mpr hb
  have hM : 0 < M := by dsimp only [M]; linarith [volume_pos N]
  have hR : k*r ≤ 2 := common_neighbor_resistance N x y hxy B
    (fun h ↦ G.irrefl (hx x h)) (fun h ↦ G.irrefl (hy y h))
    (fun j hj ↦ by simp [N,ofGraph, hx j hj])
    (fun j hj ↦ by simp [N,ofGraph, hy j hj])
  have hsquare : k^2*r^2 ≤ 4 := by
    have hp : 0 ≤ k*r := mul_nonneg hk.le hr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (by linarith only [hp] : 0 ≤ 2+k*r)]
  change 2*M^2 < k^2*A at hgain
  have hnet : M^2*r^2 < 2*A := by
    apply lt_of_mul_lt_mul_left (a := k^2)
    have hmul := mul_le_mul_of_nonneg_right hsquare (sq_nonneg M)
    · nlinarith only [hmul,hgain]
    · exact sq_nonneg k
  have hpositive : 0 < A/M - M/2*r^2 := by
    apply pos_of_mul_pos_right (a := M) _ hM.le
    field_simp [hM.ne']
    linarith only [hnet]
  have he := true_add_edge_comparison N x y (volume_pos N)
  rw [← kemeny_eq_weighted_resistance (x := i), ← kemeny_eq_weighted_resistance (x := i)] at he
  change A/M-M/2*r^2 ≤ _ at he
  rw [graph_addUnit G hG x y hxy hn]
  exact sub_pos.mp (hpositive.trans_le he)

#print axioms common_neighbor_resistance
#print axioms profitable_common_neighbors
end KiwiLean.S0007.Electrical
