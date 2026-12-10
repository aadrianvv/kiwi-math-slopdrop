import KiwiLean.Wave36_5Similarity
import KiwiLean.Wave36_5Inversions
import Mathlib.Tactic.Abel

namespace KiwiLean.Wave36_5Sharp

open Finset
open KiwiLean.Wave36_5Induction KiwiLean.Wave36_5Kendall KiwiLean.Wave36_5Metric
open KiwiLean.Wave36_5Orbit KiwiLean.Wave36_5Lower KiwiLean.Wave36_5Similarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def targetSq (n : ℕ) : ℝ := 3*((n:ℝ)+1)*(n:ℝ)/(2*((n:ℝ)+2))

noncomputable def target (n : ℕ) : ℝ := Real.sqrt (targetSq n)

theorem targetSq_nonneg (n : ℕ) : 0 ≤ targetSq n := by unfold targetSq; positivity

theorem normalized_lower_from_span (n : ℕ)
    (span : ∀ p : P n, ((inversions p).card:ℝ)^2 ≤ targetSq n *
        (∑ q ∈ inversions p, ((q.2.val:ℝ)-q.1.val))) :
    ∀ p q : P n, ((swapGraph n).dist p q:ℝ) ≤ target n * ‖normalized q-normalized p‖ := by
  intro p q
  let u := p⁻¹*q
  have hd : (swapGraph n).dist p q = (inversions u.symm).card := by
    have H := graph_dist_left p⁻¹ p q
    rw [inv_mul_cancel] at H
    rw [← H,SimpleGraph.dist_comm]
    exact graph_dist_eq_inversions u
  have he : ‖normalized q-normalized p‖^2 =
      ∑ z ∈ inversions u.symm, ((z.2.val:ℝ)-z.1.val) := by
    rw [normalized_wordSquare,wordSquare_eq_inversion_spans]
    change 2*(∑ z ∈ inversions u.symm, ((z.2.val:ℝ)-z.1.val))/2 = _
    ring
  have hnn : 0 ≤ target n * ‖normalized q-normalized p‖ := by unfold target; positivity
  apply (sq_le_sq₀ (Nat.cast_nonneg _) hnn).mp
  rw [hd,mul_pow,he,target,Real.sq_sqrt (targetSq_nonneg n)]
  exact span u.symm

/-- Attainment and rigidity for the edge-normalized distortion problem,
assuming only the finite weighted inversion inequality. -/
theorem sharp_distortion_and_similarity_of_span (n : ℕ) (hn : 0 < n)
    (span : ∀ p : P n, ((inversions p).card:ℝ)^2 ≤ targetSq n *
      (∑ q ∈ inversions p, ((q.2.val:ℝ)-q.1.val))) :
    (∀ p : P n, ∀ j : Fin n, ‖normalized (p*adjSwap j)-normalized p‖ ≤ 1) ∧
    (∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ target n*‖normalized q-normalized p‖) ∧
    (∀ (f : P n → E) (D : ℝ), (∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1) →
      (∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ D*‖f q-f p‖) →
      targetSq n ≤ D^2) ∧
    (∀ (f : P n → E),
      ((∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1) ∧
        (∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ target n*‖f q-f p‖)) ↔
      ∃ (t : E) (Φ : plane n →ₗᵢ[ℝ] E), ∀ p, f p = t + Φ (centeredOrbit p)) := by
  refine ⟨?_,normalized_lower_from_span n span,?_,?_⟩
  · intro p i
    exact (normalized_edge p i).le
  · intro f D edge lower
    exact sharp_distortion_lower n hn f edge D lower
  · intro f
    constructor
    · rintro ⟨edge,lower⟩
      exact optimal_similarity n hn f edge (target n) (Real.sq_sqrt (targetSq_nonneg n)) lower
    · rintro ⟨t,Φ,h⟩
      constructor
      · intro p i
        rw [h (p*adjSwap i), h p, centeredOrbit_realizes_congruent,normalized_edge]
      · intro p q
        rw [h q,h p,centeredOrbit_realizes_congruent]
        exact normalized_lower_from_span n span p q

#print axioms sharp_distortion_and_similarity_of_span

omit [InnerProductSpace ℝ E] in
theorem walk_lipschitz {n : ℕ} (f : P n → E)
    (edge : ∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1)
    {p q : P n} (w : (swapGraph n).Walk p q) :
    ‖f q-f p‖ ≤ (w.length:ℝ) := by
  induction w with
  | nil => simp
  | @cons p r q h w ih =>
    obtain ⟨i,hi⟩ := h
    have H := edge p i
    rw [← hi] at H
    change ‖f q-f p‖ ≤ ((w.length+1:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    have eq : f q-f p = (f q-f r)+(f r-f p) := by abel
    calc
      _ ≤ ‖f q-f r‖+‖f r-f p‖ := by rw [eq]; exact norm_add_le _ _
      _ ≤ _ := add_le_add ih H

omit [InnerProductSpace ℝ E] in
theorem dist_lipschitz_iff_edge {n : ℕ} (f : P n → E) :
    (∀ p q : P n, ‖f q-f p‖ ≤ ((swapGraph n).dist p q:ℝ)) ↔
      (∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1) := by
  constructor
  · intro h p i
    have E : (swapGraph n).dist p (p*adjSwap i) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr ⟨i,rfl⟩
    simpa only [E,Nat.cast_one] using h p (p*adjSwap i)
  · intro edge p q
    obtain ⟨w,hw⟩ := (swapGraph_connected n).exists_walk_length_eq_dist p q
    simpa only [hw] using walk_lipschitz f edge w

omit [InnerProductSpace ℝ E] in
theorem finite_distortion_injective {n : ℕ} (f : P n → E) (D : ℝ)
    (lower : ∀ p q : P n, ((swapGraph n).dist p q:ℝ) ≤ D*‖f q-f p‖) :
    Function.Injective f := by
  intro p q h
  have H := lower p q
  rw [← h,sub_self,norm_zero,mul_zero] at H
  have hz : (swapGraph n).dist p q=0 := by exact_mod_cast (le_antisymm H (Nat.cast_nonneg _))
  exact (swapGraph_connected n).dist_eq_zero_iff.mp hz

#print axioms dist_lipschitz_iff_edge
#print axioms finite_distortion_injective

theorem sharp_inversion_span (n : ℕ) (hn : 0 < n) (p : P n) :
    ((inversions p).card:ℝ)^2 ≤ targetSq n * ∑ q ∈ inversions p, ((q.2.val:ℝ)-q.1.val) := by
  have H := (KiwiLean.Wave36_5.InversionBound.sharp_gap_ratio p (by omega : 2 ≤ n+1)).1
  simpa [inversions, KiwiLean.Wave36_5.InversionBound.inversions,
    KiwiLean.Wave36_5.InversionBound.inversionGaps,targetSq,Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num] using H

/-- Sharp Euclidean distortion and uniqueness for the permutohedron graph,
in every real inner product space, under unit-edge normalization. Here the
graph has n+1 labels, and the sharp distortion is square root of targetSq n. -/
theorem sharp_distortion_and_similarity (n : ℕ) (hn : 0 < n) :
    (∀ p : P n, ∀ j : Fin n, ‖normalized (p*adjSwap j)-normalized p‖ ≤ 1) ∧
    (∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ target n*‖normalized q-normalized p‖) ∧
    (∀ (f : P n → E) (D : ℝ), (∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1) →
      (∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ D*‖f q-f p‖) →
      targetSq n ≤ D^2) ∧
    (∀ (f : P n → E),
      ((∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1) ∧
        (∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ target n*‖f q-f p‖)) ↔
      ∃ (t : E) (Φ : plane n →ₗᵢ[ℝ] E), ∀ p, f p = t + Φ (centeredOrbit p)) :=
  sharp_distortion_and_similarity_of_span n hn (sharp_inversion_span n hn)

/-- For distinct pairs, equality in the optimal orbit lower-distance
comparison occurs exactly at reversal pairs. -/
theorem orbit_worst_pairs (n : ℕ) (hn : 0 < n) {p q : P n} (hp : p ≠ q) :
    (((swapGraph n).dist p q:ℝ)^2 = targetSq n*‖normalized q-normalized p‖^2) ↔
      q = p*Fin.revPerm := by
  let u := p⁻¹*q
  have hdist : (swapGraph n).dist p q = (inversions u.symm).card := by
    have H := graph_dist_left p⁻¹ p q
    rw [inv_mul_cancel] at H
    rw [← H,SimpleGraph.dist_comm]
    exact graph_dist_eq_inversions u
  have pos : 0 < ((inversions u.symm).card:ℝ) := by
    rw [← hdist]
    exact_mod_cast (show 0 < (swapGraph n).dist p q from (swapGraph_connected n).pos_dist_of_ne hp)
  have he : ‖normalized q-normalized p‖^2 =
      ∑ z ∈ inversions u.symm, ((z.2.val:ℝ)-z.1.val) := by
    rw [normalized_wordSquare,wordSquare_eq_inversion_spans]
    change 2*(∑ z ∈ inversions u.symm, ((z.2.val:ℝ)-z.1.val))/2 = _
    ring
  have H := (KiwiLean.Wave36_5.InversionBound.sharp_gap_ratio u.symm (by omega : 2 ≤ n+1)).2
    (show 0 < (KiwiLean.Wave36_5.InversionBound.inversions u.symm:ℝ) from pos)
  have I : (((inversions u.symm).card:ℝ)^2 =
       targetSq n * ∑ z ∈ inversions u.symm, ((z.2.val:ℝ)-z.1.val)) ↔ u.symm=Fin.revPerm := by
    simpa [inversions, KiwiLean.Wave36_5.InversionBound.inversions,
      KiwiLean.Wave36_5.InversionBound.inversionGaps,targetSq,Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num] using H
  rw [hdist,he,I]
  have revsymm : (Fin.revPerm : P n).symm = Fin.revPerm := rfl
  constructor
  · intro h
    have HH : u=Fin.revPerm := by simpa only [Equiv.symm_symm,revsymm] using congrArg Equiv.symm h
    have J := congrArg (fun z : P n => p*z) HH
    simpa [u] using J
  · intro h
    have HH : u=Fin.revPerm := by simp [u,h]
    exact congrArg Equiv.symm HH |>.trans revsymm

#print axioms sharp_distortion_and_similarity
#print axioms orbit_worst_pairs
end KiwiLean.Wave36_5Sharp
