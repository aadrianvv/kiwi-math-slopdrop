import KiwiLean.R552.QuadraticMixed

/-! The tested edge-toggle lower bound for arbitrary finitely indexed
distinct eligible edges. The row bound here is a cardinality of touching edges. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem freeProbability_antitone {x : ℝ} (hx : 0 ≤ x) {A B : Finset V} (h : A ⊆ B) :
    freeProbability G x B ≤ freeProbability G x A := by
  apply gibbsMean_mono G hx
  intro M
  unfold freeTest
  by_cases hB : B ⊆ free M.1
  · simp [hB,h.trans hB]
  · have H : 0 ≤ (if A ⊆ free M.1 then (1:ℝ) else 0) := by split <;> norm_num
    simpa [hB] using H

theorem freeProbability_two_lower {d : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hD : ∀ u, G.degree u ≤ d) (hxd : x*d ≤ 1/6) (A : Finset V) (a b : V) :
    freeProbability G x A / 2 ≤ freeProbability G x (insert a (insert b A)) := by
  have H (B : Finset V) (u : V) : freeProbability G x B ≤
      (7/6:ℝ)*freeProbability G x (insert u B) := by
    refine (freeProbability_add_vertex G hx B u).trans ?_
    apply mul_le_mul_of_nonneg_right _ (freeProbability_nonneg G hx _)
    have h := mul_le_mul_of_nonneg_left (show (G.degree u:ℝ) ≤ d by exact_mod_cast hD u) hx
    linarith
  have h₁ := H A b
  have h₂ := H (insert b A) a
  linarith [freeProbability_nonneg G hx (insert a (insert b A))]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem reserved_edge_toggle_energy (p q : ι → V) (w : ι → ℝ)
    (hinj : Function.Injective fun i => s(p i,q i))
    (hE : ∀ i, G.Adj (p i) (q i)) {d : ℕ} (hd : 0 < d)
    {x : ℝ} (hx : 0 ≤ x) (hD : ∀ u, G.degree u ≤ d) (hxd : x*d ≤ 1/6)
    (A : Finset V) (hA : ∀ i, Disjoint A s(p i,q i).toFinset)
    (hrow : ∀ i, ((univ.filter (fun j => ∃ z, z ∈ s(p i,q i) ∧ z ∈ s(p j,q j))).card:ℝ)
      ≤ 2*d) :
    x*freeProbability G x A*(∑ i, w i^2)/8 ≤
      gibbsMean G x (fun M => (∑ i, w i * (selectedFlag s(p i,q i) M * freeTest A M))^2) := by
  classical
  let Y (M : Finset (Sym2 V)) := ∑ i, w i * (selectedFlag s(p i,q i) M * freeTest A M)
  let F (i : ι) := testedToggle A x (p i) (q i)
  let Z (M : Finset (Sym2 V)) := ∑ i, w i*F i M
  let P := freeProbability G x A
  let S := ∑ i, w i^2
  have hP : 0 ≤ P := freeProbability_nonneg G hx A
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hcov : x*P*S/2 ≤ gibbsMean G x (fun M => Y M*Z M) := by
    dsimp only [Y,Z,F]
    rw [gibbsMean_weighted_mixed G p q w hinj hE x A hA]
    have heq : x*P*S/2 = ∑ i, w i^2 * (x*(P/2)) := by
      dsimp [S]
      rw [← Finset.sum_mul]
      ring
    rw [heq]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (freeProbability_two_lower G hx hD hxd A (p i) (q i)) hx) (sq_nonneg _)
  let adj (i j : ι) := ∃ z, z ∈ s(p i,q i) ∧ z ∈ s(p j,q j)
  have hs : ∀ i j, adj i j ↔ adj j i := fun i j => by
    dsimp [adj]
    exact exists_congr fun _ => and_comm
  have hdiag (i : ι) : gibbsMean G x (fun M => F i M * F i M) ≤ (x+x^2)*P := by
    dsimp [F]
    rw [gibbsMean_testedToggle_diagonal G (hE i) x A (hA i)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply freeProbability_antitone G hx
    exact (subset_insert _ _).trans (subset_insert _ _)
  have hlink (i j : ι) (hij : i ≠ j) (hij' : adj i j) :
      |gibbsMean G x (fun M => F i M * F j M)| ≤ x^2*P := by
    dsimp [F]
    rw [gibbsMean_testedToggle_touching G x A (fun h => hij (hinj h)) hij']
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (freeProbability_nonneg G hx _))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply freeProbability_antitone G hx
    exact (subset_insert _ _).trans ((subset_insert _ _).trans
      ((subset_insert _ _).trans (subset_insert _ _)))
  have hsep (i j : ι) (hij : i ≠ j) (hij' : ¬ adj i j) :
      gibbsMean G x (fun M => F i M * F j M) = 0 := by
    dsimp [F]
    apply gibbsMean_testedToggle_separate G (hE i) x A (hA i) (fun h => hij (hinj h))
    rw [disjoint_left]
    intro a ha h
    apply hij'
    refine ⟨a,?_,?_⟩
    · simpa using h
    · simpa using ha
  have hvar := gibbsMean_weightedSquare_le G x w ((x+x^2)*P) (x^2*P) (2*d)
    (by positivity) F adj hs hrow hdiag hlink hsep
  have hxd' : x ≤ 1/6 := by
    have H := mul_le_mul_of_nonneg_left (show 1 ≤ (d:ℝ) by exact_mod_cast hd) hx
    linarith
  have hscalar : (x+x^2)*P + x^2*P*(2*d) ≤ 2*x*P := by
    have H := mul_le_mul_of_nonneg_right (show x+2*(x*d) ≤ 1 by linarith)
      (mul_nonneg hx hP)
    nlinarith
  exact gibbsMean_square_completion G hx Y Z (x*P*S) hcov
    (hvar.trans (by
      change ((x+x^2)*P + x^2*P*(2*d))*S ≤ 2*(x*P*S)
      have HH := mul_le_mul_of_nonneg_right hscalar hS
      nlinarith only [HH]))

#print axioms reserved_edge_toggle_energy
end KiwiLean.R552
