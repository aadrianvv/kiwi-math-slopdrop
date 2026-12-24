import KiwiLean.R552.QuadraticReservedEnergy
import KiwiLean.R552.Codegrees

/-! Specialization of the toggle field to the actual edge set outside a
prescribed reserve, with the incident-edge row bound supplied by degrees. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def eligibleToggleEdges (A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => Disjoint A e.toFinset)

def toggleEdgeWeight (σ : V → ℝ) (e : Sym2 V) : ℝ := ∑ a ∈ e.toFinset, σ a

def matchingToggleWeight (A : Finset V) (σ : V → ℝ) : ℝ :=
  ∑ e ∈ eligibleToggleEdges G A, (toggleEdgeWeight σ e)^2

theorem eligible_touching_card {d : ℕ} (hD : ∀ u, G.degree u ≤ d)
    (A : Finset V) (a b : V) :
    #{j : ↥(eligibleToggleEdges G A) | ∃ z, z ∈ s(a,b) ∧ z ∈ (j : Sym2 V)} ≤ 2*d := by
  classical
  let R : Finset ↥(eligibleToggleEdges G A) :=
    univ.filter (fun j => ∃ z, z ∈ s(a,b) ∧ z ∈ (j : Sym2 V))
  have hm : Set.MapsTo (fun j : ↥(eligibleToggleEdges G A) => (j : Sym2 V))
      (↑R : Set _) (↑(G.incidenceFinset a ∪ G.incidenceFinset b) : Set _) := by
    intro j hj
    obtain ⟨z,hz,hjz⟩ := (mem_filter.mp hj).2
    have hE : (j:Sym2 V) ∈ G.edgeSet :=
      G.mem_edgeFinset.mp (mem_filter.mp j.2).1
    change (j:Sym2 V) ∈ G.incidenceFinset a ∪ G.incidenceFinset b
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact mem_union.mpr (Or.inl (G.mem_incidenceFinset.mpr ⟨hE,hjz⟩))
    · exact mem_union.mpr (Or.inr (G.mem_incidenceFinset.mpr ⟨hE,hjz⟩))
  have hcard := card_le_card_of_injOn (fun j : ↥(eligibleToggleEdges G A) => (j : Sym2 V))
    hm Subtype.val_injective.injOn
  have H := card_union_le (G.incidenceFinset a) (G.incidenceFinset b)
  rw [G.card_incidenceFinset_eq_degree,G.card_incidenceFinset_eq_degree] at H
  exact hcard.trans (H.trans (by have ha := hD a; have hb := hD b; omega))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem covered_weight (M : Matching G) (σ : V → ℝ) :
    (∑ a ∈ covered M.1, σ a) = ∑ e ∈ M.1, toggleEdgeWeight σ e := by
  unfold covered toggleEdgeWeight
  apply Finset.sum_biUnion
  intro e he f hf hne
  change Disjoint e.toFinset f.toFinset
  rw [Finset.disjoint_left]
  intro a ha hb
  exact M.2.2 he hf hne (Sym2.mem_toFinset.mp ha) (Sym2.mem_toFinset.mp hb)

private theorem eligible_score (A : Finset V) (σ : V → ℝ) (M : Matching G)
    (hA : A ⊆ free M.1) :
    (∑ i : ↥(eligibleToggleEdges G A), toggleEdgeWeight σ i * selectedFlag i M.1) =
      ∑ a ∈ covered M.1, σ a := by
  classical
  have hh : M.1 ⊆ eligibleToggleEdges G A := by
    intro e he
    refine mem_filter.mpr ⟨G.mem_edgeFinset.mpr (M.2.1 e he),?_⟩
    rw [disjoint_left]
    exact fun a ha ha' => mem_free.mp (hA ha) e he (Sym2.mem_toFinset.mp ha')
  rw [sum_coe_sort (eligibleToggleEdges G A) (fun e => toggleEdgeWeight σ e * selectedFlag e M.1),covered_weight G M σ]
  rw [← sum_subset hh (fun e _ h => by simp [selectedFlag,h])]
  exact sum_congr rfl fun e he => by simp [selectedFlag,he]

theorem literal_reserved_toggle_energy {d : ℕ} (hd : 0 < d)
    {x : ℝ} (hx : 0 ≤ x) (hD : ∀ u, G.degree u ≤ d) (hxd : x*d ≤ 1/6)
    (A : Finset V) (σ : V → ℝ) :
    x*freeProbability G x A*matchingToggleWeight G A σ/8 ≤
      gibbsMean G x (fun M => (if A ⊆ free M then (∑ a ∈ covered M, σ a)^2 else 0)) := by
  classical
  let E := ↥(eligibleToggleEdges G A)
  have he (i : E) : ∃ a b : V, s(a,b) = (i:Sym2 V) := by
    obtain ⟨⟨a,b⟩,h⟩ := Sym2.mk_surjective (i:Sym2 V)
    exact ⟨a,b,h⟩
  choose p q hp using he
  have hinj : Function.Injective fun i => s(p i,q i) := by
    intro i j h
    simpa only [hp,Subtype.coe_inj] using h
  have hE (i : E) : G.Adj (p i) (q i) := by
    have hh := G.mem_edgeFinset.mp (mem_filter.mp i.2).1
    rwa [←hp i] at hh
  have hA (i : E) : Disjoint A s(p i,q i).toFinset := by
    rw [hp]
    exact (mem_filter.mp i.2).2
  have hrow (i : E) :
      ((univ.filter (fun j => ∃ z, z ∈ s(p i,q i) ∧ z ∈ s(p j,q j))).card:ℝ) ≤ 2*d := by
    have h := eligible_touching_card G hD A (p i) (q i)
    simp only [hp] at h ⊢
    exact_mod_cast h
  have H := reserved_edge_toggle_energy G p q (fun i => toggleEdgeWeight σ i)
    hinj hE hd hx hD hxd A hA hrow
  simp only [hp] at H
  rw [sum_coe_sort (eligibleToggleEdges G A) (fun e => (toggleEdgeWeight σ e)^2)] at H
  change x*freeProbability G x A*matchingToggleWeight G A σ/8 ≤ _ at H
  refine H.trans_eq ?_
  apply gibbsMean_congr
  intro M
  by_cases hh : A ⊆ free M.1
  · simp only [freeTest,hh,ite_true,mul_one]
    exact congrArg (·^2) (eligible_score G A σ M hh)
  · simp [freeTest,hh]

#print axioms literal_reserved_toggle_energy

end KiwiLean.R552
