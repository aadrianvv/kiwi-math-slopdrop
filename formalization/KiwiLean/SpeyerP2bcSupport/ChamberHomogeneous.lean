module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualCollision

@[expose] public section
namespace KiwiLean.Speyer.Structure
open MvPolynomial
open scoped BigOperators Classical
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

theorem weighted_chamber_vandermonde_dvd
    (weight : FinOrder (n+1) → MvPolynomial (Fin (n+1)) K)
    (hweight : ∀ s i j, i < j → adjacent s i j →
      rename (collapse i j) (weight (flipOrder s i j)) = rename (collapse i j) (weight s)) :
    vandermonde n ∣ commonNumerator weight := by
  apply product_edgeFactor_dvd (allEdges n) _ (fun a ha => (Finset.mem_filter.mp ha).2)
  intro a ha
  have he : a.1 < a.2 := (Finset.mem_filter.mp ha).2
  unfold commonNumerator
  apply sum_collapse_zero_of_involution a.1 a.2 (adjacentSwap a.1 a.2)
  intro s
  change rename (collapse a.1 a.2) (weight (swapWhenAdjacent a.1 a.2 s) *
    (pathSign (swapWhenAdjacent a.1 a.2 s) * pathComplement (swapWhenAdjacent a.1 a.2 s))) = _
  by_cases h : adjacent s a.1 a.2
  · rw [swapWhenAdjacent_of_adjacent _ _ _ h,
      map_mul (rename _) (weight (flipOrder s a.1 a.2)) _,
      hweight s a.1 a.2 he h,signedComplement_flip_adjacent s _ _ he h,mul_neg,← map_mul]
  · have hnot : a ∉ pathEdges s := fun H => h ((pathEdges_iff_adjacent s _ _ he).mp H)
    rw [swapWhenAdjacent_of_not_adjacent _ _ _ h,map_mul,map_mul (rename _),
      pathComplement_collapse_zero s a ha hnot,mul_zero,mul_zero,neg_zero]

theorem edgeFactor_totalDegree {I : Type*} [LinearOrder I] (a : I × I) (ha : a.1 < a.2) :
    (edgeFactor (K:=K) a).totalDegree = 1 := by
  apply le_antisymm
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · apply Nat.succ_le_of_lt
    refine Nat.pos_of_ne_zero ?_
    intro h
    have hc := (totalDegree_eq_zero_iff_eq_C.mp h)
    change edgeFactor (K:=K) a = C ((edgeFactor (K:=K) a).coeff 0) at hc
    have H := congrArg (fun p : MvPolynomial I K => p.coeff (Finsupp.single a.1 1)) hc
    have Hne : Finsupp.single a.1 (1:ℕ) ≠ Finsupp.single a.2 1 := by
      intro he
      simpa [ha.ne] using congrArg (fun d : I →₀ ℕ => d a.1) he
    simp [edgeFactor,coeff_X,Ne.symm Hne] at H

theorem ordered_edge_prod_totalDegree {I : Type*} [LinearOrder I] (S : Finset (I × I))
    (hS : ∀ a ∈ S, a.1 < a.2) :
    (∏ a ∈ S, edgeFactor (K:=K) a).totalDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have H : ∀ b ∈ S, b.1 < b.2 := fun b hb => hS b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,totalDegree_mul_of_isDomain,
      edgeFactor_totalDegree a (hS a (Finset.mem_insert_self _ _)),ih H,Nat.add_comm]
    · rw [edgeFactor,sub_ne_zero]
      exact fun he => (hS a (Finset.mem_insert_self _ _)).ne (X_injective he)
    · exact product_edgeFactor_nonzero S H

/-- An adjacent-compatible numerator whose degree is below the path length
has zero chamber sum: cancellation removes all poles, leaving no degree. -/
theorem weighted_chamber_numerator_zero
    (weight : FinOrder (n+1) → MvPolynomial (Fin (n+1)) K)
    (hdeg : ∀ s, (weight s).totalDegree < n)
    (hweight : ∀ s i j, i < j → adjacent s i j →
      rename (collapse i j) (weight (flipOrder s i j)) = rename (collapse i j) (weight s)) :
    commonNumerator weight = 0 := by
  obtain ⟨Q,hQ⟩ := weighted_chamber_vandermonde_dvd weight hweight
  have he (a) (ha : a ∈ allEdges n) : a.1 < a.2 := (Finset.mem_filter.mp ha).2
  have hv : (vandermonde n : MvPolynomial (Fin (n+1)) K) ≠ 0 :=
    product_edgeFactor_nonzero _ he
  have hV : (vandermonde n : MvPolynomial (Fin (n+1)) K).totalDegree = (allEdges n).card :=
    ordered_edge_prod_totalDegree _ he
  have hCard (s : FinOrder (n+1)) : (pathEdges s).card = n := by simp [pathEdges]
  have hS (s : FinOrder (n+1)) : n ≤ (allEdges n).card :=
    by simpa only [hCard s] using Finset.card_le_card (pathEdges_subset s)
  have hP (s : FinOrder (n+1)) : (pathSign (K:=K) s).totalDegree = 0 := by
    have H : pathSign (K:=K) s = C (∏ k : Fin n, if s k.castSucc < s k.succ then 1 else -1) := by
      simp only [pathSign,map_prod]
      apply Finset.prod_congr rfl
      intro k _
      split <;> simp_all
    rw [H,totalDegree_C]
  have hb : (commonNumerator weight).totalDegree < (allEdges n).card := by
    refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    apply Finset.sup_lt_iff (by have := hdeg (Equiv.refl _); have := hS (Equiv.refl _); change 0 < (allEdges n).card; omega) |>.mpr
    intro s _
    have ht := totalDegree_mul (weight s) (pathSign s * pathComplement s)
    have hst := totalDegree_mul (pathSign (K:=K) s) (pathComplement s)
    rw [hP,zero_add] at hst
    have hp : (pathComplement (K:=K) s).totalDegree = (allEdges n).card - n := by
      rw [pathComplement,ordered_edge_prod_totalDegree,Finset.card_sdiff_of_subset (pathEdges_subset s),hCard]
      exact fun a ha => he a (Finset.mem_sdiff.mp ha).1
    have := hdeg s
    have := hS s
    omega
  by_contra hn
  have hq : Q ≠ 0 := fun h => hn (by simp [hQ,h])
  rw [hQ,totalDegree_mul_of_isDomain hv hq,hV] at hb
  omega

#print axioms weighted_chamber_numerator_zero
end KiwiLean.Speyer.Structure
