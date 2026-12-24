module

public import KiwiLean.P6a.PathBasic
public import KiwiLean.P6a.GraphEntropy
public import KiwiLean.P6a.MixtureStability

/-! Common nonneighbors of adjacent pairs are controlled by the slack
in the clique collision inequality for a tight law. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Real

namespace TightLaw

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} {w : Finset V → ℝ}

private noncomputable def path (G : SimpleGraph V) [DecidableRel G.Adj] (i j k : V) : ℝ :=
  if G.Adj i j ∧ ¬ G.Adj i k ∧ ¬ G.Adj j k then 1 else 0

/-- When the endpoints are adjacent, insert both into their common
neighborhood within a tight clique. The omitted mass pays for both. -/
private lemma outside_pair (l : TightLaw G x w) {S : Finset V} (hS : S ∈ support w) (i j : V) :
    x i + x j ≤ ∑ k ∈ S, x k * (absent G i k + absent G j k - path G i j k) := by
  by_cases hij : G.Adj i j
  · obtain ⟨cl, ht⟩ := l.tight S (mem_filter.mp hS).2
    let A := S.filter (fun k => G.Adj i k ∧ G.Adj j k)
    have hc : G.IsClique (A : Set V) := cl.subset (fun k hk => (mem_filter.mp hk).1)
    have hc' : G.IsClique (↑(insert i (insert j A)) : Set V) := by
      rw [coe_insert, coe_insert]
      apply (hc.insert (a := j) (fun k hk _ => (mem_filter.mp hk).2.2)).insert
      intro k hk _
      rcases hk with rfl | hk
      · exact hij
      exact (mem_filter.mp hk).2.1
    have hu := l.feasible _ hc'
    rw [sum_insert (show i ∉ insert j A by simp [A,hij.ne]),
      sum_insert (show j ∉ A by simp [A])] at hu
    have hh := sum_filter_add_sum_filter_not S (fun k => G.Adj i k ∧ G.Adj j k) x
    rw [ht] at hh
    have he (k : V) : x k * (absent G i k + absent G j k - path G i j k) =
        if ¬ (G.Adj i k ∧ G.Adj j k) then x k else 0 := by
      by_cases hi : G.Adj i k <;> by_cases hj : G.Adj j k <;> simp [absent,path,hij,hi,hj]
    simp_rw [he]
    rw [← sum_filter]
    unfold A at hu
    linarith only [hu,hh]
  · simp only [path, hij, false_and, ite_false, sub_zero, mul_add, sum_add_distrib]
    exact add_le_add (l.outside hS i) (l.outside hS j)

variable [Nonempty V]

/-- Average over tight cliques to count the common nonneighbors. -/
private lemma pair_count (l : TightLaw G x w) (i j : V) :
    (∑ k, path G i j k) ≤ (∑ k, absent G i k) + (∑ k, absent G j k) -
      (x i + x j) * Fintype.card V := by
  have ha : x i + x j ≤
      (∑ k, (absent G i k + absent G j k - path G i j k)) / (Fintype.card V:ℝ) := by
    rw [← l.support_average]
    calc
      _ = ∑ S ∈ support w, w S * (x i + x j) := by rw [← sum_mul, l.support_sum, one_mul]
      _ ≤ _ := sum_le_sum fun S hS =>
        mul_le_mul_of_nonneg_left (l.outside_pair hS i j) (l.nonneg S)
  rw [le_div_iff₀ (by positivity), sum_sub_distrib, sum_add_distrib] at ha
  exact le_sub_comm.mp ha

omit [DecidableEq V] [Nonempty V] in
private lemma path_count (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((badPaths G).card : ℝ) = ∑ i, ∑ j, ∑ k, path G i j k := by
  classical
  rw [badPaths, ← sum_boole]
  simp only [Fintype.sum_prod_type, path]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split <;> simp_all

omit [Nonempty V] in
/-- The gap between nonadjacency density and mean primal weight
controls induced paths of length two in the complement. -/
theorem badPaths_le (l : TightLaw G x w) :
    ((badPaths G).card : ℝ) / (Fintype.card V : ℝ)^3 ≤
      2 * (density G - (∑ i, x i) / Fintype.card V) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [density]
  have hd : density G = (∑ i, ∑ j, absent G i j) / (Fintype.card V : ℝ)^2 := by
    rw [density, ← sum_boole, Fintype.sum_prod_type]
    rfl
  rw [path_count, hd]
  rw [div_le_iff₀ (by positivity)]
  have ha := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => l.pair_count i j))
  refine ha.trans_eq ?_
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
  field_simp
  ring

omit [DecidableRel G.Adj] [Nonempty V] in
lemma average_collision (l : TightLaw G x w) :
    (∑ S ∈ support w, w S * collision x S) = (∑ i, x i) / Fintype.card V := by
  simpa only [collision, sq] using l.support_average x

end TightLaw

/-- Near optimality of the entropy bound forces few induced paths in the
complement, uniformly over all finite nonempty graphs. -/
theorem badPaths_stability {h : ℝ → ℝ} (H : Scalar.Profile h) {p ε : ℝ}
    (hp : 0 < p) (hp' : p < 1) (he : 0 < ε) :
    ∃ δ > 0, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], density G ≤ p+δ →
      ∀ z : V → ℝ, (∀ i, 0 < z i) → Feasible G z →
        -(∑ i, log (z i)) ≤ (Fintype.card V:ℝ)*(h p+δ) →
          ((badPaths G).card:ℝ) ≤ ε*(Fintype.card V:ℝ)^3 := by
  obtain ⟨η,hη,hstable⟩ := H.mixture_stability_finset hp hp' (show 0 < ε/4 by positivity)
  refine ⟨min η (ε/4), lt_min hη (by positivity), ?_⟩
  intro V _ _ _ G _ hd z hz hf hlog
  obtain ⟨x,w,l⟩ := exists_tightLaw G
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  have he' : -(∑ i, log (x i)) / (Fintype.card V:ℝ) ≤ h p + η := by
    rw [div_le_iff₀ hn, mul_comm]
    exact ((neg_le_neg (l.optimal hz hf)).trans hlog).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left _ _) _) hn.le)
  have hc := hstable (TightLaw.support w) w (TightLaw.collision x)
    (fun S _ => l.nonneg S) l.support_sum (fun _ hs => l.collision_mem hs)
    ((l.average_profile H).trans he') (l.average_max.2.trans
      (hd.trans (add_le_add_right (min_le_left _ _) _)))
  rw [l.average_collision] at hc
  apply (div_le_iff₀ (by positivity)).mp
  refine l.badPaths_le.trans ?_
  linarith only [hc, hd, min_le_right η (ε/4)]

end KiwiLean.P6a
