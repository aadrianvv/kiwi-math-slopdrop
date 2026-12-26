import KiwiLean.R404.RingSpanningComponents
import KiwiLean.R398.HalfRingBoxArm

/-! A uniform multiplicity tail for genuine different open
components in any finite board, regardless of its boundary.
No cluster-ensemble limit, arm constant or conditional law is assumed. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory KiwiLean.R404 KiwiLean.R404.Triangular
open scoped Classical BigOperators

theorem uniform_spanning_multiplicity :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (V : Set Site) (fin : V.Finite) (c : Site) (r t n : ℕ),
      20 ≤ r → K*r ≤ t → (siteLaw critical).real
        {ω | n ≤ (spanningPieces V (boxAround c r) (boxAround c t)ᶜ (openSites ω) fin).card}
        ≤ (1/2:ℝ)^n := by
  obtain ⟨K,hK,price⟩ := critical_boxArm_small (1/2) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro V fin c r t n hr ht
  have sub : roomPortCross V (boxAround c r) (boxAround c t)ᶜ ⊆ BoxArm c r t := by
    rintro ω ⟨x,hx,y,hy,path⟩
    exact ⟨x,hx,y,hy,path.mono inter_subset_left⟩
  exact (spanning_count_BK critical V _ _ fin n).trans (pow_le_pow_left₀
    measureReal_nonneg ((measureReal_mono sub).trans (price c r t hr ht)) n)

theorem uniform_grid_multiplicity (K:ℕ)
    (price : ∀ (V:Set Site) (fin:V.Finite) (c:Site) (r t n:ℕ),
      20≤r → K*r≤t → (siteLaw critical).real
        {ω | n ≤ (spanningPieces V (boxAround c r) (boxAround c t)ᶜ (openSites ω) fin).card} ≤ (1/2:ℝ)^n)
    (V:Set Site) (fin:V.Finite) (C:Finset Site) (r t n:ℕ) (hr:20≤r) (ht:K*r≤t) :
    (siteLaw critical).real {ω | C.card*n < (C.biUnion fun c=>
      spanningPieces V (boxAround c r) (boxAround c t)ᶜ (openSites ω) fin).card}
        ≤ (C.card:ℝ)*(1/2:ℝ)^n := by
  let E (c:Site) := {ω | n ≤ (spanningPieces V (boxAround c r) (boxAround c t)ᶜ (openSites ω) fin).card}
  have sub : {ω | C.card*n < (C.biUnion fun c=>
      spanningPieces V (boxAround c r) (boxAround c t)ᶜ (openSites ω) fin).card} ⊆ ⋃c∈C,E c := by
    intro ω big
    by_contra miss
    have cap (c) (hc:c∈C) :
        (spanningPieces V (boxAround c r) (boxAround c t)ᶜ (openSites ω) fin).card ≤ n := by
      exact (lt_of_not_ge (fun h => miss (mem_iUnion₂.mpr ⟨c,hc,h⟩))).le
    have h := (Finset.card_biUnion_le : (C.biUnion fun c=>
      spanningPieces V (boxAround c r) (boxAround c t)ᶜ (openSites ω) fin).card ≤ _)
    have hsum := Finset.sum_le_sum (s:=C) cap
    exact (not_lt_of_ge (h.trans (hsum.trans_eq (by simp)))) big
  calc _ ≤ (siteLaw critical).real (⋃c∈C,E c) := measureReal_mono sub (measure_ne_top _ _)
       _ ≤ ∑c∈C,(siteLaw critical).real (E c) := measureReal_biUnion_finset_le _ _
       _ ≤ ∑_c∈C,(1/2:ℝ)^n := Finset.sum_le_sum fun c _ => price V fin c r t n hr ht
       _ = _ := by simp

#print axioms uniform_spanning_multiplicity
#print axioms uniform_grid_multiplicity
end KiwiLean.R398.Arm.Transform.Stop.Peel
end

