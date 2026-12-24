import KiwiLean.P7a.CoreCounting

/-! Counting edges incident to the exceptional set in a bipartite core. -/

namespace KiwiLean.P7a
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S : Finset V} {f : ℝ}

namespace Core

lemma swap (h : Core G A B S f) : Core G B A S f :=
  ⟨h.ab.symm, h.bs, h.as_, by rw [union_comm B A, h.all], h.indB, h.indA, h.small, h.low⟩

private lemma disj (h : Core G A B S f) : Disjoint (A ∪ B) S :=
  disjoint_union_left.mpr ⟨h.as_, h.bs⟩

lemma total (h : Core G A B S f) : (A.card : ℝ) + B.card + S.card = size V := by
  have hc := congrArg Finset.card h.all
  rw [card_union_of_disjoint h.disj, card_union_of_disjoint h.ab, card_univ] at hc
  unfold size
  exact_mod_cast hc

private lemma split_union (v : V) {X Y : Finset V} (hd : Disjoint X Y) :
    degOn G v (X ∪ Y) = degOn G v X + degOn G v Y := by
  unfold degOn
  rw [inter_union_distrib_left, card_union_of_disjoint
    (hd.mono inter_subset_right inter_subset_right), Nat.cast_add]

lemma degree_eq (h : Core G A B S f) (v : V) :
    deg G v = degOn G v A + degOn G v B + degOn G v S := by
  rw [← split_union v h.ab, ← split_union v h.disj, h.all]
  simp [degOn, deg]

lemma degree (h : Core G A B S f) (v : V) :
    deg G v ≤ degOn G v A + degOn G v B + S.card := by
  rw [h.degree_eq]
  exact add_le_add le_rfl (degOn_le_card G v S)

private lemma sum_side (h : Core G A B S f) :
    (∑ v ∈ A, deg G v) = (∑ v ∈ A, degOn G v B) + ∑ v ∈ S, degOn G v A := by
  rw [sum_degOn_comm G S A, ← sum_add_distrib]
  refine sum_congr rfl fun v hv ↦ ?_
  have hd : G.neighborFinset v ∩ A = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    obtain ⟨hwv, hwA⟩ := mem_inter.mp hw
    exact h.indA v hv w hwA ((G.mem_neighborFinset v w).mp hwv)
  rw [h.degree_eq]
  simp [degOn, hd]

/-- Crossing edges together with the degrees on S count every edge, with
edges inside S counted twice. -/
lemma edges_le (h : Core G A B S f) :
    edges G ≤ (∑ v ∈ A, degOn G v B) + ∑ v ∈ S, deg G v := by
  have hd : (∑ v : V, deg G v) = 2 * edges G := by
    unfold deg edges
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← h.all, sum_union h.disj, sum_union h.ab, h.sum_side, h.swap.sum_side,
    sum_degOn_comm G B A] at hd
  have hs : (∑ v ∈ S, degOn G v A) + ∑ v ∈ S, degOn G v B ≤ ∑ v ∈ S, deg G v := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    rw [h.degree_eq]
    exact le_add_of_nonneg_right (degOn_nonneg G v S)
  linarith only [hs, hd]

/-- Inequality (4) of §2. -/
theorem budget (h : Core G A B S f) (hm : size V ^ 2 / 4 - f * size V ≤ edges G) :
    misses G A B + (((A.card : ℝ) - B.card) / 2) ^ 2 +
      (∑ v ∈ S, (size V / 2 - deg G v)) ≤ f * size V + (S.card : ℝ) ^ 2 / 4 := by
  unfold misses
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hid : (size V - (S.card : ℝ)) ^ 2 = ((A.card : ℝ) + B.card) ^ 2 :=
    congrArg (· ^ 2) (by linarith only [h.total] : size V - (S.card : ℝ) = A.card + (B.card : ℝ))
  linarith only [hm, h.edges_le, hid]

lemma cost_nonneg (h : Core G A B S f) (v : V) (hv : v ∈ S) :
    0 ≤ size V / 2 - deg G v := by
  have hn : 0 ≤ size V := by unfold size; positivity
  linarith only [h.low v hv, hn]

end Core

end KiwiLean.P7a
