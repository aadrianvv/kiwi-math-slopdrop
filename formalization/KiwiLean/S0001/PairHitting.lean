import KiwiLean.S0001.CutGenerator
import KiwiLean.S0001.KilledSet
import KiwiLean.S0001.SetUniformization

open scoped BigOperators Topology
namespace KiwiLean.S0001.PairHitting
open Cut
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Independent continuous-time coordinate evolution, represented by
nonnegative jump rates (the diagonal is immaterial to the generator). -/
def pairRates (q : V → V → ℝ) (x z : V × V) : ℝ :=
  (if x.2 = z.2 then q x.1 z.1 else 0) + (if x.1 = z.1 then q x.2 z.2 else 0)

omit [Fintype V] in
lemma pairRates_nonneg (q : V → V → ℝ) (hq : ∀ x z, 0 ≤ q x z) :
    ∀ x z, 0 ≤ pairRates q x z := by
  intro x z; unfold pairRates
  apply add_nonneg <;> split <;> simp [hq]

omit [Fintype V] in
lemma pairRates_path (q : V → V → ℝ) (hq : ∀ x z, 0 ≤ q x z)
    (hi : PathIrreducible q) : PathIrreducible (pairRates q) := by
  intro x z
  have hfirst : ∀ (u v t : V), Relation.ReflTransGen (fun u v ↦ 0 < q u v) u v →
      Relation.ReflTransGen (fun u v ↦ 0 < pairRates q u v) (u,t) (v,t) := by
    intro u v t h
    induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      apply ih.tail
      simp only [pairRates, ite_true]
      exact add_pos_of_pos_of_nonneg hs (by split <;> simp [hq])
  have hsecond : ∀ (u v t : V), Relation.ReflTransGen (fun u v ↦ 0 < q u v) u v →
      Relation.ReflTransGen (fun u v ↦ 0 < pairRates q u v) (t,u) (t,v) := by
    intro u v t h
    induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      apply ih.tail
      simp only [pairRates, ite_true]
      exact add_pos_of_nonneg_of_pos (by split <;> simp [hq]) hs
  exact (hfirst x.1 z.1 x.2 (hi x.1 z.1)).trans
    (hsecond x.2 z.2 z.1 (hi x.2 z.2))

def diagonal : Finset (V × V) := Finset.univ.filter (fun x => x.1 = x.2)

lemma mem_diagonal (x : V × V) : x ∈ diagonal ↔ x.1 = x.2 := by simp [diagonal]

/-- The expected uniformized first entrance time of the independent pair
into the diagonal exists and is the unique nonnegative solution of its
finite Dirichlet equations. -/
theorem pair_hitting_solution (q : V → V → ℝ) (hq : ∀ x z, 0 ≤ q x z)
    (hi : PathIrreducible q) (y : V) :
    ∃! h : V × V → ℝ, (∀ x, 0 ≤ h x) ∧ (∀ x, x.1 = x.2 → h x = 0) ∧
      ∀ x, x.1 ≠ x.2 → (∑ z, pairRates q x z * (h x - h z)) = 1 := by
  have hirr := pathIrreducible_cut _ (pairRates_path q hq hi)
  have hB : (diagonal : Finset (V × V)).Nonempty := ⟨(y,y), by simp [diagonal]⟩
  simpa only [mem_diagonal] using
    KilledSet.exists_unique_dirichlet (pairRates q) (fun _ => 1) diagonal
      (pairRates_nonneg q hq) hirr (fun _ => zero_le_one) hB

/-- A pair-chain Dirichlet solution is equal to the sum of its exact killed
uniformization survival series, i.e. the expected meeting time defined by
uniformized holding intervals of mean `1/r`. -/
theorem pair_hitting_series (q : V → V → ℝ) (hq : ∀ x z, 0 ≤ q x z)
    (h : V × V → ℝ) (r : ℝ) (hr : 0 < r)
    (hcap : ∀ x, ∑ z, pairRates q x z ≤ r)
    (h0 : ∀ x, 0 ≤ h x) (hb : ∀ x, x.1 = x.2 → h x = 0)
    (heq : ∀ x, x.1 ≠ x.2 → (∑ z, pairRates q x z * (h x - h z)) = 1)
    (x : V × V) :
    HasSum (fun n => HittingSeries.evolve
      (SetSeries.step (Uniformization.transition (pairRates q) (fun _ => 1) r) diagonal)
      n (SetSeries.alive diagonal) x / r) (h x) := by
  apply SetUniformization.uniformization_hitting_series _ _ _ _ _
  · exact pairRates_nonneg q hq
  · intro; norm_num
  · exact hr
  · simpa using hcap
  · exact h0
  · intro z hz; exact hb z ((mem_diagonal z).1 hz)
  · intro z hz; exact heq z (fun he => hz ((mem_diagonal z).2 he))

end
end KiwiLean.S0001.PairHitting

#print axioms KiwiLean.S0001.PairHitting.pair_hitting_solution
#print axioms KiwiLean.S0001.PairHitting.pair_hitting_series
