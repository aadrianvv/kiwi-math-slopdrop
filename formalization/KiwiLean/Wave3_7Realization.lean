import KiwiLean.Wave3_7Requests
import KiwiLean.Wave3_7Host
import KiwiLean.Wave3_7GeometricAssembly

/-! Unconditional geometric realization. The site count sets the number of
smooth host corners and the maximum request size sets a single host dilation. -/
namespace KiwiLean.Wave3_7
open Finset Set Polynomial
noncomputable section

/-- Place a finite list of prepared grafts and positive-offset cuts on one lattice host. -/
theorem realize_requests_with_charts (d : ℕ) (grafts : List (GraftRequest (HostAxis d)))
    (cuts : List ℕ) (p : ℕ) (hp : 0<p) (hm : ∀ m ∈ cuts, 0<m) :
    ∃ (K : Set (HostAxis d → ℝ)) (B : ℚ[X])
      (chart : Fin grafts.length → LatticeLinearEquiv (HostAxis d))
      (apex : Fin grafts.length → HostAxis d → ℤ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (∀ i : Fin grafts.length,
        let D := (grafts.get i).2
        let O := {x | chartHeight (chart i) D.height x <
          chartLevel (chart i) (apex i) D.height D.baseHeight}
        K ∩ O = ((chart i).place (apex i) '' graftCap D.height D.freeRegion D.baseHeight) ∩ O) ∧
      (∀ i : Fin cuts.length, ∃ (L : LatticeLinearEquiv (HostAxis d)) (t : HostAxis d → ℤ),
        IsExposed ℝ K (L.place t '' graftSection (cutHeightOn (HostAxis d) p)
          (closedOrthant (HostAxis d)) (cuts.get i))) ∧
      Nonempty (RequestTrace grafts cuts p K) ∧
      ∀ k : ℕ, 0<k →
      ((dilatedLattice k K).ncard:ℚ) = B.eval (k:ℚ) +
        (grafts.map fun g => ((dilatedLattice k g.1).ncard:ℚ)).sum -
        (cuts.map fun m => (Nat.card (StrictCut (Fintype.card (HostAxis d)) p (m*k)):ℚ)).sum := by
  classical
  let I := Fin grafts.length ⊕ Fin cuts.length
  let N := Fintype.card I
  let idx := Fintype.equivFin I
  let size : I → ℕ := Sum.elim (fun i => (grafts.get i).2.neighborhood_subset_box.choose) cuts.get
  let b := ∑ s : I, size s
  let T := 2*b+1
  let site (s : I) := (idx s).val+1
  let chart (s : I) := lowerChainChart d (site s)
  let apex (s : I) := lowerChainApex d T (site s)
  let P := lowerChainHost d N T
  have far : 2*b<T := Nat.lt_succ_self _
  have small (s : I) : size s≤b := single_le_sum (fun i _ => Nat.zero_le (size i)) (mem_univ s)
  have incl (s : I) : requestedNeighborhood grafts cuts p chart apex s ⊆
      lowerChainNeighborhood d T b (site s) := by
    cases s with
    | inl i =>
      apply Set.image_mono
      intro x hx a
      obtain ⟨hl,hu⟩ := (grafts.get i).2.neighborhood_subset_box.choose_spec hx a
      exact ⟨hl,hu.trans (by exact_mod_cast small (Sum.inl i))⟩
    | inr i =>
      apply Set.image_mono
      intro x hx a
      obtain ⟨hl,hu⟩ := cut_neighborhood_subset_box p (cuts.get i) hp hx a
      exact ⟨hl,hu.trans (by exact_mod_cast small (Sum.inr i))⟩
  have inside (s : I) : requestedNeighborhood grafts cuts p chart apex s ⊆ P :=
    (incl s).trans (lowerChain_neighborhood_subset d N T b (idx s) (by omega) far.le)
  have disjoint (s t : I) (hst : s≠t) :
      Disjoint (requestedNeighborhood grafts cuts p chart apex s)
        (requestedNeighborhood grafts cuts p chart apex t) := by
    have hh : site s≠site t := fun h =>
      hst (idx.injective (Fin.ext (Nat.succ.inj h)))
    exact (lowerChain_neighborhood_disjoint d T b _ _ far hh).mono (incl s) (incl t)
  obtain ⟨G,hopen,hne,hG,hdis⟩ := lowerChain_protected_open d N T b far
  obtain ⟨x₀,hx₀⟩ := hne
  have outside {x} (hx : x∈G) (s : I) :
      x ∉ requestedNeighborhood grafts cuts p chart apex s :=
    fun h => Set.disjoint_left.mp (hdis (idx s)) hx (incl s h)
  obtain ⟨K,hcv,hr,_,hkeep,hsites,hfacets,htrace,B,hB⟩ := realize_graft_and_cut_requests_with_charts P
    (lowerChainHost_integral ..) (lowerChainHost_convex ..) grafts cuts p hp
    (fun i => hm _ (List.get_mem ..)) chart apex (fun s => lowerChainHost_in_orthant d N T (site s))
    inside disjoint x₀ (hG hx₀) (outside hx₀)
  have gsub : G⊆K := fun x hx => hkeep x (hG hx) (outside hx)
  exact ⟨K,B,fun i => chart (.inl i),fun i => apex (.inl i),
    hr,hcv,⟨x₀,interior_maximal gsub hopen hx₀⟩,hsites,
    (fun i => ⟨chart (.inr i),apex (.inr i),hfacets i⟩),⟨htrace.choose⟩,hB⟩

/-- Count-only projection of the same disjoint assembly. -/
theorem realize_requests (d : ℕ) (grafts : List (GraftRequest (HostAxis d)))
    (cuts : List ℕ) (p : ℕ) (hp : 0<p) (hm : ∀ m ∈ cuts, 0<m) :
    ∃ (K : Set (HostAxis d → ℝ)) (B : ℚ[X]), IsRationalPolytope K ∧ Convex ℝ K ∧
      (interior K).Nonempty ∧ ∀ k : ℕ, 0<k →
      ((dilatedLattice k K).ncard:ℚ) = B.eval (k:ℚ) +
        (grafts.map fun g => ((dilatedLattice k g.1).ncard:ℚ)).sum -
        (cuts.map fun m => (Nat.card (StrictCut (Fintype.card (HostAxis d)) p (m*k)):ℚ)).sum := by
  obtain ⟨K,B,_,_,hr,hcv,hint,_,_,_,hB⟩ := realize_requests_with_charts d grafts cuts p hp hm
  exact ⟨K,B,hr,hcv,hint,hB⟩

#print axioms realize_requests_with_charts

/-- All prescribed lower periods and the penultimate period occur in the count
of one full-dimensional convex rational polytope, modulo an ordinary polynomial.
The dimension is d+2. -/
theorem geometric_period_polynomial (d : ℕ) (target : ℕ → ℕ) (hp : ∀ j≤d+1, 0<target j) :
    ∃ (K : Set (HostAxis d → ℝ)) (Q : ℚ[X]) (F : ℕ → ℕ → ℚ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      (∀ k : ℕ, 0<k → ((dilatedLattice k K).ncard:ℚ) =
        Q.eval (k:ℚ)+∑ j ∈ range (d+2), (k:ℚ)^j*F j k) ∧
      ∀ j≤d+1, ∀ t, (∀ k : ℕ, F j (k+t)=F j k) ↔ target j ∣ t := by
  have hc : Fintype.card (HostAxis d)=d+2 := by simp [HostAxis,Nat.add_comm]
  obtain ⟨gs,cs,Q,F,hm,he,hr⟩ := signed_request_periods d (HostAxis d) hc target hp
  obtain ⟨K,B,hK,hcv,ho,hB⟩ := realize_requests d gs cs _ (hp (d+1) le_rfl) hm
  refine ⟨K,B+Q,F,hK,hcv,ho,?_,hr⟩
  intro k hk
  rw [hB k hk,eval_add]
  linarith only [he k hk]

#print axioms geometric_period_polynomial
end
end KiwiLean.Wave3_7
