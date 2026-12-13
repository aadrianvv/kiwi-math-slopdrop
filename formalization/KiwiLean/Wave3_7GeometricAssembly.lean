import KiwiLean.Wave3_7ChartCut
import KiwiLean.Wave3_7ChartGraft
import Mathlib.Data.List.OfFn

/-! Assemble a prescribed finite list of caps and strict cuts on disjoint
charts of one integral host. The subtraction from the penultimate cuts
and the polynomial corrections from the grafts are both exact. -/
namespace KiwiLean.Wave3_7
open Set Polynomial
noncomputable section

variable {J : Type*} [Fintype J]

/-- The assigned closed corner neighborhood in the common host. -/
def requestedNeighborhood (grafts : List (Σ Q : Set (J → ℝ), PreparedOrthantGraft Q))
    (cuts : List ℕ) (p : ℕ)
    (chart : Fin grafts.length ⊕ Fin cuts.length → LatticeLinearEquiv J)
    (apex : Fin grafts.length ⊕ Fin cuts.length → J → ℤ) :
    Fin grafts.length ⊕ Fin cuts.length → Set (J → ℝ)
  | .inl i =>
    let g := grafts.get i
    (chart (.inl i)).place (apex (.inl i)) ''
      graftCorner g.2.height (closedOrthant J) g.2.cutHeight
  | .inr i =>
    (chart (.inr i)).place (apex (.inr i)) ''
      graftCorner (cutHeightOn J p) (closedOrthant J) (cuts.get i)

/-- With disjoint fitted corner charts in a common lattice host, a convex
rational polytope realizes the exact prescribed signed list of counts,
modulo an ordinary polynomial. Every unused host point is retained. -/
theorem realize_graft_and_cut_requests_with_charts
    (P₀ : Set (J → ℝ)) (h₀ : IsIntegralPolytope P₀) (hconv : Convex ℝ P₀)
    (grafts : List (Σ Q : Set (J → ℝ), PreparedOrthantGraft Q))
    (cuts : List ℕ) (p : ℕ) (hp : 0 < p) (hM : ∀ i : Fin cuts.length, 0 < cuts.get i)
    (chart : Fin grafts.length ⊕ Fin cuts.length → LatticeLinearEquiv J)
    (apex : Fin grafts.length ⊕ Fin cuts.length → J → ℤ)
    (cover : ∀ s, P₀ ⊆ (chart s).place (apex s) '' closedOrthant J)
    (inside : ∀ s, requestedNeighborhood grafts cuts p chart apex s ⊆ P₀)
    (hdisj : ∀ s t, s ≠ t → Disjoint (requestedNeighborhood grafts cuts p chart apex s)
      (requestedNeighborhood grafts cuts p chart apex t))
    (anchor : J → ℝ) (ha : anchor ∈ P₀)
    (hfar : ∀ s, anchor ∉ requestedNeighborhood grafts cuts p chart apex s) :
    ∃ K : Set (J → ℝ), Convex ℝ K ∧ IsRationalPolytope K ∧ K ⊆ P₀ ∧
      (∀ x ∈ P₀, (∀ s, x ∉ requestedNeighborhood grafts cuts p chart apex s) → x ∈ K) ∧
      (∀ i : Fin grafts.length,
        let D := (grafts.get i).2
        let L := chart (.inl i)
        let t := apex (.inl i)
        let O := {x | chartHeight L D.height x < chartLevel L t D.height D.baseHeight}
        K ∩ O = (L.place t '' graftCap D.height D.freeRegion D.baseHeight) ∩ O) ∧
      ∃ B : ℚ[X], ∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard : ℚ) = B.eval (k : ℚ) +
        (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum -
          (cuts.map fun m => (Nat.card (StrictCut (Fintype.card J) p (m*k)) : ℚ)).sum := by
  let N := requestedNeighborhood grafts cuts p chart apex
  let cs (i : Fin cuts.length) : ChartCutSite P₀ := {
    chart := chart (.inr i)
    apex := apex (.inr i)
    p := p
    offset := cuts.get i
    denominatorPositive := hp
    offsetPositive := hM i
    cover := cover (.inr i)
    inside := inside (.inr i) }
  let gs (i : Fin grafts.length) : GraftSite P₀ :=
    (grafts.get i).2.toGraftSite (chart (.inl i)) (apex (.inl i)) (cover (.inl i)) (inside (.inl i))
  have eqG (i : Fin grafts.length) : graftCorner (gs i).h P₀ (gs i).b = N (.inl i) :=
    (grafts.get i).2.toGraftSite_corner _ _ _ _
  let cutList := List.ofFn cs
  let graftList := List.ofFn gs
  have cd : cutList.Pairwise (fun s t => Disjoint s.neighborhood t.neighborhood) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hdisj (.inr i) (.inr j) (fun he => hij.ne (Sum.inr.inj he))
  have gd : graftList.Pairwise (fun s t => Disjoint (graftCorner s.h P₀ s.b) (graftCorner t.h P₀ t.b)) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    rw [eqG,eqG]
    exact hdisj (.inl i) (.inl j) (fun he => hij.ne (Sum.inl.inj he))
  obtain ⟨hsub,hPr,hPc,hkeep,hcuts⟩ := cut_family_count h₀ hconv cutList cd
  let P := cutFamily cutList P₀
  have local_eq (s : GraftSite P₀) (hs : s ∈ graftList) :
      graftCorner s.h P s.b = graftCorner s.h P₀ s.b := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    ext x
    constructor
    · intro hx
      exact ⟨hsub hx.1,hx.2⟩
    · intro hx
      refine ⟨hkeep x hx.1 (fun t ht => ?_),hx.2⟩
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
      have hx' := hx
      rw [eqG] at hx'
      exact fun hh => disjoint_left.mp (hdisj (.inl i) (.inr j) (by simp)) hx' hh
  have above {x : J → ℝ} (hx : x ∈ P₀) (hf : ∀ i, x ∉ N (.inl i)) (s : GraftSite P₀)
      (hs : s ∈ graftList) : s.b ≤ s.h x := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    by_contra! h
    have hc : x ∈ graftCorner (gs i).h P₀ (gs i).b := ⟨hx,h.le⟩
    rw [eqG] at hc
    exact hf i hc
  have haP : anchor ∈ P := hkeep anchor ha (by
    intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact hfar (.inr i))
  obtain ⟨hKc,hKr,hKsub,C,hgrafts⟩ := graft_family_count
    h₀ graftList gd P hPc hPr hsub local_eq anchor haP (above ha fun i => hfar (.inl i))
  obtain ⟨A,hA⟩ := h₀.count
  refine ⟨graftFamily graftList P,hKc,hKr,hKsub.trans hsub,?_,?_,A+C,?_⟩
  · intro x hx hxN
    apply graftFamily_keeps graftList (hkeep x hx (by
      intro c hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      exact hxN (.inr i)))
    exact above hx (fun i => hxN (.inl i))
  · intro i
    have hh := graftFamily_lower graftList gd hPc hsub
      (fun s hs ↦ (local_eq s hs).symm ▸ inter_subset_left) (gs i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    change graftFamily graftList P ∩ {x | (gs i).h x < (gs i).a} = _
    rw [hh]
    congr 1
    exact chart_cap_eq ..
  · intro k hk
    have heG : (graftList.map fun s => s.capCount k).sum =
        (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum := by
      unfold graftList
      rw [List.map_ofFn,← List.ofFn_getElem_eq_map grafts _]
      congr 1
      apply congrArg List.ofFn
      funext i
      exact (grafts.get i).2.toGraftSite_count _ _ _ _ hk
    have heC : (cutList.map fun s => s.removedCount k).sum =
        (cuts.map fun m => Nat.card (StrictCut (Fintype.card J) p (m*k))).sum := by
      unfold cutList
      rw [List.map_ofFn,← List.ofFn_getElem_eq_map cuts _]
      rfl
    have hCut := congrArg (Nat.cast : ℕ → ℚ) (hcuts k hk)
    rw [heC,Nat.cast_add,Nat.cast_list_sum,List.map_map,(hA k hk).2] at hCut
    rw [hgrafts k hk,heG,eval_add]
    simpa [Function.comp_def] using (show
        ((dilatedLattice k P).ncard : ℚ) + (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum +
          C.eval (k : ℚ) = A.eval (k : ℚ) + C.eval (k : ℚ) +
          (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum -
          (cuts.map fun m => (Nat.card (StrictCut (Fintype.card J) p (m*k)) : ℚ)).sum from by
        simp only [Function.comp_def] at hCut
        linarith only [hCut])

/-- The count-only formulation of the same simultaneous construction. -/
theorem realize_graft_and_cut_requests
    (P₀ : Set (J → ℝ)) (h₀ : IsIntegralPolytope P₀) (hconv : Convex ℝ P₀)
    (grafts : List (Σ Q : Set (J → ℝ), PreparedOrthantGraft Q))
    (cuts : List ℕ) (p : ℕ) (hp : 0 < p) (hM : ∀ i : Fin cuts.length, 0 < cuts.get i)
    (chart : Fin grafts.length ⊕ Fin cuts.length → LatticeLinearEquiv J)
    (apex : Fin grafts.length ⊕ Fin cuts.length → J → ℤ)
    (cover : ∀ s, P₀ ⊆ (chart s).place (apex s) '' closedOrthant J)
    (inside : ∀ s, requestedNeighborhood grafts cuts p chart apex s ⊆ P₀)
    (hdisj : ∀ s t, s ≠ t → Disjoint (requestedNeighborhood grafts cuts p chart apex s)
      (requestedNeighborhood grafts cuts p chart apex t))
    (anchor : J → ℝ) (ha : anchor ∈ P₀)
    (hfar : ∀ s, anchor ∉ requestedNeighborhood grafts cuts p chart apex s) :
    ∃ K : Set (J → ℝ), Convex ℝ K ∧ IsRationalPolytope K ∧ K ⊆ P₀ ∧
      (∀ x ∈ P₀, (∀ s, x ∉ requestedNeighborhood grafts cuts p chart apex s) → x ∈ K) ∧
      ∃ B : ℚ[X], ∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard : ℚ) = B.eval (k : ℚ) +
        (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum -
          (cuts.map fun m => (Nat.card (StrictCut (Fintype.card J) p (m*k)) : ℚ)).sum := by
  obtain ⟨K,hKc,hKr,hKsub,hkeep,_,B,hB⟩ := realize_graft_and_cut_requests_with_charts
    P₀ h₀ hconv grafts cuts p hp hM chart apex cover inside hdisj anchor ha hfar
  exact ⟨K,hKc,hKr,hKsub,hkeep,B,hB⟩

#print axioms realize_graft_and_cut_requests_with_charts
#print axioms realize_graft_and_cut_requests
end
end KiwiLean.Wave3_7
