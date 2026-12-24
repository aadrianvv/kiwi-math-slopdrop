module

public import KiwiLean.P6a.GraphEntropyAverage
public import KiwiLean.P6a.Entropy

/-! The expected weight of nonadjacent pairs controls clique entropies. -/
@[expose] public section
namespace KiwiLean.P6a.TightLaw
open Finset Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : V → ℝ} {w : Finset V → ℝ} {S T : Finset V}

def collision (x : V → ℝ) (S : Finset V) := ∑ i ∈ S, x i ^ 2

lemma collision_mem (l : TightLaw G x w) (hS : S ∈ support w) :
    collision x S ∈ Set.Ioc (0 : ℝ) 1 := by
  have ht := (l.tight S (mem_filter.mp hS).2).2
  have hs : S.Nonempty := by
    by_contra! h
    simp [h] at ht
  refine ⟨sum_pos (fun i _ => pow_pos (l.pos i) 2) hs, ?_⟩
  refine le_trans (sum_le_sum (g := x) ?_) ht.le
  intro i hi
  have hi' : x i ≤ 1 :=
    (single_le_sum (f := x) (fun j _ => (l.pos j).le) hi).trans_eq ht
  exact pow_le_of_le_one (l.pos i).le hi' (by decide)

variable [DecidableRel G.Adj]

def absent (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ :=
  if ¬ G.Adj i j then 1 else 0

private def overlap (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    (S T : Finset V) : ℝ :=
  ∑ i ∈ S, x i * ∑ j ∈ T, x j * absent G i j

omit [Fintype V] [DecidableEq V] in
private lemma overlap_comm (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ)
    (S T : Finset V) : overlap G x S T = overlap G x T S := by
  simp only [overlap, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [absent, G.adj_comm, mul_left_comm]

/-- Insert i into the part of the clique adjacent to i. Tightness implies
the remaining vertices carry at least the mass of i. -/
lemma outside (l : TightLaw G x w) (hT : T ∈ support w) (i : V) :
    x i ≤ ∑ j ∈ T, x j * absent G i j := by
  obtain ⟨cl, ht⟩ := l.tight T (mem_filter.mp hT).2
  let A := T.filter (G.Adj i)
  have hc : G.IsClique (A : Set V) :=
    cl.subset (fun j hj => (mem_filter.mp hj).1)
  have hc' : G.IsClique (↑(insert i A) : Set V) := by
    rw [coe_insert]
    exact hc.insert (fun j hj _ => (mem_filter.mp hj).2)
  have h := l.feasible (insert i A) hc'
  rw [sum_insert (show i ∉ A by simp [A])] at h
  have hh := sum_filter_add_sum_filter_not T (G.Adj i) x
  rw [ht] at hh
  simp only [absent, mul_ite, mul_one, mul_zero, ← sum_filter]
  unfold A at h
  linarith only [h, hh]

private lemma overlap_ge (l : TightLaw G x w) (S : Finset V) (hT : T ∈ support w) :
    collision x S ≤ overlap G x S T := by
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (outside l hT i) (l.pos i).le

/-- The expected overlap of independent cliques is the probability of
nonadjacency for two independent uniform vertices. -/
private lemma average_overlap (l : TightLaw G x w) :
    (∑ S ∈ support w, ∑ T ∈ support w, w S * w T * overlap G x S T) = density G := by
  let a := fun i => (∑ j, absent G i j) / (Fintype.card V : ℝ)
  have row (S : Finset V) :
      ∑ T ∈ support w, w S * w T * overlap G x S T = w S * ∑ i ∈ S, x i * a i := by
    simp only [overlap, mul_assoc, ← mul_sum]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    unfold a
    rw [← l.support_average (absent G i), mul_sum]
    exact sum_congr rfl fun T _ => by simp only [mul_sum, mul_left_comm]
  simp_rw [row]
  rw [l.support_average]
  have he : (∑ i, ∑ j, absent G i j) =
      ((univ.filter fun ij : V × V => ¬ G.Adj ij.1 ij.2).card : ℝ) := by
    rw [← sum_boole, Fintype.sum_prod_type]
    rfl
  unfold density a
  rw [← he]
  simp only [div_eq_mul_inv, ← sum_mul]
  ring

omit [DecidableEq V] in
private lemma density_le (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    density G ≤ 1 := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [density, div_le_one (by positivity)]
  have he := card_le_univ (univ.filter fun ij : V × V => ¬ G.Adj ij.1 ij.2)
  rw [Fintype.card_prod, ← sq] at he
  exact_mod_cast he

/-- The expected maximum of two clique collision probabilities is at most
the nonadjacency density. -/
lemma average_max [Nonempty V] (l : TightLaw G x w) :
    let m := ∑ S ∈ support w, ∑ T ∈ support w,
      w S * w T * max (collision x S) (collision x T)
    0 < m ∧ m ≤ density G := by
  have hn : (support w).Nonempty := by
    by_contra! h
    simpa [h] using l.support_sum
  constructor
  · refine sum_pos (fun S hS => sum_pos (fun T hT => ?_) hn) hn
    exact mul_pos (mul_pos (mem_filter.mp hS).2 (mem_filter.mp hT).2)
      ((collision_mem l hS).1.trans_le (le_max_left ..))
  · rw [← average_overlap l]
    refine sum_le_sum fun S hS => sum_le_sum fun T hT => ?_
    have h := (overlap_ge l T hS).trans_eq (overlap_comm G x T S)
    exact mul_le_mul_of_nonneg_left (max_le (overlap_ge l S hT) h)
      (mul_nonneg (l.nonneg S) (l.nonneg T))

omit [DecidableRel G.Adj] in
/-- The expected profile evaluated at clique collision is bounded by the
normalized negative log product of the primal vector. -/
lemma average_profile {h : ℝ → ℝ} (l : TightLaw G x w) (p : Scalar.Profile h) :
    (∑ S ∈ support w, w S * h (collision x S)) ≤
      -(∑ i, log (x i)) / (Fintype.card V : ℝ) := by
  rw [neg_div, ← l.support_average (fun i => log (x i)), ← sum_neg_distrib]
  refine sum_le_sum fun S hS => ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left
    (p.entropy_finset S x (fun i _ => (l.pos i).le) (l.tight S (mem_filter.mp hS).2).2)
    (l.nonneg S)

/-- The entropy of a random tight clique bounds the log product. -/
theorem sum_log [Nonempty V] {h : ℝ → ℝ} (p : Scalar.Profile h) (l : TightLaw G x w) :
    ∑ i, log (x i) ≤ -(Fintype.card V : ℝ) * h (density G) := by
  obtain ⟨hm, hd⟩ := average_max l
  have h₁ := p.anti ⟨hm, hd.trans (density_le G)⟩ ⟨hm.trans_le hd, density_le G⟩ hd
  have h₂ := p.mixture (support w) (collision x) w (fun _ hS => collision_mem l hS)
    (fun S _ => l.nonneg S) l.support_sum
  have h₃ := l.average_profile p
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₄ := (le_div_iff₀ hn).mp ((h₁.trans h₂).trans h₃)
  linarith only [h₄]

end
end KiwiLean.P6a.TightLaw
