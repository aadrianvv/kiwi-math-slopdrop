module

public import KiwiLean.P6a.PosetStability
public import KiwiLean.P6a.StableVolume
public import KiwiLean.P6a.StableGridPoset

/-! The two stability conclusions for both graph polytopes. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Real

variable {h : ℝ → ℝ} {p ε : ℝ}

/-- The profile entering the stability statements can always be chosen with
strictly positive entries by restricting a minimizer to its support. -/
theorem Scalar.Profile.positive_masses (H : Scalar.Profile h) (hp : 0 < p) (hp' : p < 1) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I) (v : I → ℝ),
      (∀ i, 0 < v i) ∧ (∑ i, v i) = 1 ∧ (∑ i, v i^2) = p ∧
        -(∑ i, v i * log (v i)) = h p := by
  classical
  obtain ⟨n,z,hz,hs,hq,he⟩ := H.attained ⟨hp,hp'.le⟩
  let S := univ.filter (fun i => 0 < z i)
  have heq (g : ℝ → ℝ) (hg : g 0 = 0) : (∑ i : S, g (z i)) = ∑ i, g (z i) := by
    refine (sum_attach S (fun i => g (z i))).trans ?_
    refine sum_subset (subset_univ _) ?_
    intro i hi h
    have := not_lt.mp (fun hzi => h (mem_filter.mpr ⟨hi,hzi⟩))
    rw [le_antisymm this (hz i),hg]
  have hs' : ∑ i : S, z i = 1 := (heq id rfl).trans hs
  have hn : Nonempty S := by
    by_contra! h
    simp at hs'
  refine ⟨S,inferInstance,inferInstance,hn,fun i => z i,fun i =>
    (mem_filter.mp i.property).2,hs',(heq (· ^ 2) (by norm_num)).trans hq,?_⟩
  rw [heq (fun x => x*log x) (by simp)]
  exact he

/-- A graph near the upper rate or its complement near the lower rate has
the same multipartite structure. Taking the complement of the conclusion
gives the disjoint-clique description at the lower rate. -/
theorem graph_polytope_stability (H : Scalar.Profile h) (hp : 0 < p) (hp' : p < 1)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hq : ∑ i, v i^2 = p) (he : -(∑ i, v i * log (v i)) = h p)
    (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      (let n := Fintype.card V
       exp ((n:ℝ)*(-h p-δ)) ≤ gridVolume G ∨
       exp ((n:ℝ)*(-h p-δ)) ≤ stableVolume G ∨
       (n.factorial:ℝ) * gridVolume Gᶜ ≤ exp ((n:ℝ)*(h p+δ)) ∨
       (n.factorial:ℝ) * stableVolume Gᶜ ≤ exp ((n:ℝ)*(h p+δ))) →
      |density G - p| ≤ ε ∧ ∃ c : V → I, (∀ i, |partMass c i - v i| ≤ ε) ∧
        (mismatch G.Adj (fun x y => c x ≠ c y) : ℝ) ≤ ε*(Fintype.card V:ℝ)^2 := by
  have ht : NearVolume h p (fun {V} _ _ _ G _ =>
      ∃ c : V → I, (∀ i, |partMass c i - v i| ≤ ε) ∧
        (mismatch G.Adj (fun x y => c x ≠ c y) : ℝ) ≤ ε*(Fintype.card V:ℝ)^2) :=
    graph_stability H hp hp' v hv hs hq he hε
  obtain ⟨δ,hd,N,hN⟩ := (density_stability H hp hp' hε).and ht
  refine ⟨δ,hd,N,?_⟩
  intro V _ _ _ G _ hn hg hh
  apply hN V G hn hg
  rcases hh with ha|ha|ha
  · exact ha
  · exact ha.trans (stableVolume_le_gridVolume G)
  have hl : ((Fintype.card V).factorial:ℝ) * stableVolume Gᶜ ≤
      exp ((Fintype.card V:ℝ)*(h p+δ)) :=
    ha.elim (fun h => (mul_le_mul_of_nonneg_left (stableVolume_le_gridVolume Gᶜ)
      (Nat.cast_nonneg _)).trans h) id
  rw [show (Fintype.card V:ℝ)*(-h p-δ) = -((Fintype.card V:ℝ)*(h p+δ)) by ring,
    exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine (stable_volume_product G).trans ?_
  rw [mul_comm _ (gridVolume G),mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (gridVolume_nonneg G)

end KiwiLean.P6a
