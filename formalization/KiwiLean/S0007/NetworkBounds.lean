import KiwiLean.S0007.KemenyWalk
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Graph comparison facts used in the corridor replacement. Rayleigh
monotonicity is proved under a vertex embedding: the old connected core
need not span the new graph. The uniform distance bound is for actual
unit-conductance graphs, with no resistance inequality postulated. -/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def energy (N : Network V) (f : V → ℝ) : ℝ :=
  (∑ i, ∑ j, N.c i j*(f i-f j)^2)/2

lemma energy_nonnegative (N : Network V) (f : V → ℝ) : 0 ≤ energy N f :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (N.nonneg _ _) (sq_nonneg _)) (by norm_num)

lemma voltage_energy (N : Network V) (s t : V) :
    energy N (voltage N s t) = resistance N s t := by
  unfold energy
  rw [← Cut.fullL_energy N.c N.symm, voltage_pair, voltage_ground, sub_zero]
  rfl

private lemma laplacian_sub (N : Network V) (f g : V → ℝ) (i : V) :
    Cut.fullL N.c (fun j ↦ f j-g j) i = Cut.fullL N.c f i-Cut.fullL N.c g i := by
  unfold Cut.fullL
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dual variational principle: every trial potential gives a certified
lower bound on effective resistance, attained at the unit potential. -/
theorem resistance_variational (N : Network V) (s t : V) (f : V → ℝ) :
    2*(f s-f t) - energy N f ≤ resistance N s t := by
  let v := voltage N s t
  have hn := energy_nonnegative N (fun j ↦ f j-v j)
  unfold energy at hn
  rw [← Cut.fullL_energy N.c N.symm] at hn
  simp_rw [laplacian_sub, sub_mul, mul_sub, Finset.sum_sub_distrib] at hn
  have hv : (∑ i, v i*Cut.fullL N.c v i) = resistance N s t := by
    exact (Cut.fullL_energy N.c N.symm v).trans (voltage_energy N s t)
  have hc : (∑ i, v i*Cut.fullL N.c f i) = f s-f t := voltage_pair N f s t
  have hc' : (∑ i, f i*Cut.fullL N.c v i) = f s-f t :=
    (Cut.fullL_symm_pair N.c N.symm f v).trans hc
  change _ ≤ _
  have hf : (∑ i, f i*Cut.fullL N.c f i) = energy N f := Cut.fullL_energy N.c N.symm f
  linarith only [hn,hv,hc,hc',hf]

omit [DecidableEq V] [DecidableEq W] in
private lemma nonneg_sum_embedding (e : W ↪ V) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f (e i)) ≤ ∑ j, f j := by
  calc
    _ = ∑ j ∈ univ.map e, f j := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ hf j)

/-- Rayleigh's law also for adding *new vertices* as well as arbitrary
nonnegative conductances. -/
theorem rayleigh_embedded (A : Network W) (B : Network V) (e : W ↪ V)
    (h : ∀ i j, A.c i j ≤ B.c (e i) (e j)) (s t : W) :
    resistance B (e s) (e t) ≤ resistance A s t := by
  let v := voltage B (e s) (e t)
  let F := fun i j ↦ B.c i j*(v i-v j)^2
  have hF (i j : V) : 0 ≤ F i j := mul_nonneg (B.nonneg _ _) (sq_nonneg _)
  have hE : energy A (fun i ↦ v (e i)) ≤ energy B v := by
    unfold energy
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ ∑ i, ∑ j, F (e i) (e j) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h i j) (sq_nonneg _)
      _ ≤ ∑ i, ∑ j, F (e i) j := Finset.sum_le_sum fun i _ ↦
          nonneg_sum_embedding e (F (e i)) (hF (e i))
      _ ≤ _ := nonneg_sum_embedding e (fun i ↦ ∑ j, F i j)
          (fun i ↦ Finset.sum_nonneg fun j _ ↦ hF i j)
  have hV := resistance_variational A s t (fun i ↦ v (e i))
  have hg : v (e t) = 0 := voltage_ground B (e s) (e t)
  rw [hg, sub_zero] at hV
  have he : energy B v = resistance B (e s) (e t) := voltage_energy B _ _
  change 2*resistance B (e s) (e t) - _ ≤ _ at hV
  linarith

/-- The current carried by a single bond when its endpoints are terminals
is at most one; the other outward currents are nonnegative. -/
lemma own_bond_drop (N : Network V) (x y : V) (hne : x ≠ y) :
    N.c x y*resistance N x y ≤ 1 := by
  let v := voltage N x y
  have hl := voltage_laplacian N x y x
  have h : (∑ j, N.c x j*(v x-v j)) = 1 := by
    simpa [Cut.fullL, v, Cut.cutDelta, hne] using hl
  have hp (j : V) : 0 ≤ N.c x j*(v x-v j) :=
    mul_nonneg (N.nonneg _ _) (sub_nonneg.mpr (voltage_le_resistance N x y j))
  have hm := Finset.single_le_sum (fun j _ ↦ hp j) (mem_univ y)
  rw [h] at hm
  have hg : v y = 0 := voltage_ground N x y
  rw [hg,sub_zero] at hm
  exact hm

lemma voltage_drop_along_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (s t : V) {i j : V} (w : G.Walk i j) :
    voltage (ofGraph G hG) s t i - voltage (ofGraph G hG) s t j ≤ (w.length : ℝ) := by
  let N := ofGraph G hG
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    have h := own_bond_drop N a b hab.ne
    have hc : N.c a b = 1 := by simp [N,ofGraph,hab]
    rw [hc,one_mul] at h
    have hv := (abs_le.mp (abs_transfer_le N a b s t)).2.trans h
    rw [reciprocity] at hv
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    change voltage N s t a-voltage N s t c ≤ _
    change voltage N s t b-voltage N s t c ≤ _ at ih
    linarith only [hv,ih]

theorem resistance_le_graph_distance (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (s t : V) :
    resistance (ofGraph G hG) s t ≤ (G.dist s t : ℝ) := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist s t
  have hh := voltage_drop_along_walk G hG s t p
  simpa only [voltage_ground, sub_zero, hp, resistance] using hh

theorem resistance_lt_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (s t : V) :
    resistance (ofGraph G hG) s t < (Fintype.card V : ℝ) := by
  obtain ⟨p,hp⟩ := hG.preconnected.exists_isPath s t
  have hh := voltage_drop_along_walk G hG s t p
  rw [voltage_ground, sub_zero] at hh
  exact hh.trans_lt (by exact_mod_cast hp.length_lt)

#print axioms rayleigh_embedded
#print axioms resistance_lt_card
end KiwiLean.S0007.Electrical
