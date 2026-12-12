module

public import KiwiLean.SpeyerP2bcSupport.P2bQuotientDegreeAll
public import KiwiLean.SpeyerP2bcSupport.P2bBlockBridge

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem coeff_mul_eq_first_supported {R : Type*} [Semiring R] (P Q : R[X]) (a b : ℕ)
    (hP : ∀ i < a, P.coeff i=0) (hQ : ∀ j < b, Q.coeff j=0) :
    (P*Q).coeff (a+b) = P.coeff a * Q.coeff b := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (a,b) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)]
  intro k hk hne
  have K := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  by_cases h : k.1 < a
  · rw [hP _ h,zero_mul]
  · have H : k.2 < b := by
      by_contra! hh
      apply hne
      exact Prod.ext (by omega) (by omega)
    rw [hQ _ H,mul_zero]

theorem centeredCut_last_chart_no_coloops {n : ℕ} (M : Matroid (Fin (n+1)))
    (hg : M.E=univ) (hc : ∀ i, ¬M.IsColoop i) (F : Set (Fin (n+1)))
    (hp : F ≠ univ) (s : FinOrder (n+1)) (hs : refinesPoint s (centeredCutPoint F)) :
    let x := centeredCutPoint F
    ∀ i, ¬(canonicalBlock M s x hs (levelAt s x (Fin.last n))).IsColoop i := by
  intro x i H
  let k := levelAt s x (Fin.last n)
  let f := blockEnumeration s s x hs k
  have HI := blockEnumeration_injective s s x hs k
  have HR := blockEnumeration_range M s s x hs hs k
  change ((blockMatroid M x (x.val (s (Fin.last n)))).comap f).IsColoop i at H
  have HC := (chart_coloop _ _ HI HR i).mp H
  change (blockMatroid M x (x.val (s (Fin.last n)))).IsColoop (f i) at HC
  rw [blockMatroid_last_cut M hg F hp s hs,contract_isColoop_iff] at HC
  exact hc _ HC.1

theorem centeredCut_first_chart_nonloops {n : ℕ} (M : Matroid (Fin (n+1)))
    (hn : ∀ i, M.IsNonloop i) (F : Set (Fin (n+1))) (hne : F.Nonempty)
    (s : FinOrder (n+1)) (hs : refinesPoint s (centeredCutPoint F)) :
    let x := centeredCutPoint F
    ∀ i, (canonicalBlock M s x hs (levelAt s x 0)).IsNonloop i := by
  intro x i
  let a := levelAt s x 0
  let f := blockEnumeration s s x hs a
  have H := blockEnumeration_range M s s x hs hs a
  change Set.range f = (blockMatroid M x (x.val (s 0))).E at H
  rw [blockMatroid_first_cut M F hne s hs,restrict_ground_eq] at H
  change ((blockMatroid M x (x.val (s 0))).comap f).IsNonloop i
  rw [blockMatroid_first_cut M F hne s hs,chart_nonloop,restrict_isNonloop_iff]
  exact ⟨hn (f i),H ▸ mem_range_self i⟩

theorem centeredCut_first_chart_positive_rank {n : ℕ} (M : Matroid (Fin (n+1)))
    (hn : ∀ i, M.IsNonloop i) (F : Set (Fin (n+1))) (hne : F.Nonempty)
    (s : FinOrder (n+1)) (hs : refinesPoint s (centeredCutPoint F)) :
    let x := centeredCutPoint F
    1 ≤ (canonicalBlock M s x hs (levelAt s x 0)).eRank.toNat := by
  intro x
  let T := canonicalBlock M s x hs (levelAt s x 0)
  have he : T.IsNonloop 0 := centeredCut_first_chart_nonloops M hn F hne s hs 0
  have H := T.eRk_le_eRank {0}
  rw [he.eRk_eq] at H
  exact ENat.toNat_le_toNat H (by rw [←eRk_ground]; exact finite_eRk _ _)

noncomputable def cutQWeight {n : ℕ} (M : Matroid (Fin (n+2))) (F : Set (Fin (n+2)))
    (z : Fin (n+2) → ℝ) : ℝ :=
  ∑ s, if refinesPoint s (centeredCutPoint F) then
    penultimateQWeight M s z / tiedDen s (centeredCutPoint F) z else 0

theorem cutQWeight_exact_product {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E=univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i) (hr : 2 ≤ M.eRank.toNat)
    (F : Set (Fin (n+2))) (hne : F.Nonempty) (hp : F ≠ univ) (s : FinOrder (n+2))
    (hs : refinesPoint s (centeredCutPoint F)) (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    let x := centeredCutPoint F
    let a := levelAt s x 0
    let b := levelAt s x (Fin.last (n+1))
    let N := canonicalBlock M s x hs a
    let T := canonicalBlock M s x hs b
    cutQWeight M F z = if T.eRank.toNat=0 then 0 else
      (localQuotientPoly N (localBlockLabels s s x hs z a) false).coeff (N.eRank.toNat-1) *
      (localQuotientPoly T (localBlockLabels s s x hs z b) true).coeff (T.eRank.toNat-1) := by
  intro x a b N T
  let d := M.eRank.toNat-2
  let P := localQuotientPoly N (localBlockLabels s s x hs z a) false
  let Q := localQuotientPoly T (localBlockLabels s s x hs z b) true
  change _ = if T.eRank.toNat=0 then 0 else P.coeff (N.eRank.toNat-1)*Q.coeff (T.eRank.toNat-1)
  have e : cutQWeight M F z = (P*Q).coeff d := by
    refine (Finset.sum_congr rfl (fun t _ => ?_)).trans
      (centeredCut_factorization M hG F hne hp s hs z d)
    have E := eval_symbolicLocalWeight true M d t z
    rw [symbolicLocalWeight] at E
    have H : quotientPolyWeightMode (K:=ℝ) true t (orderBasisFlag M t) =
       KiwiLean.Speyer.Structure.quotientPolyWeight t (orderBasisFlag M t) := by
      simp only [quotientPolyWeightMode,KiwiLean.Speyer.Structure.quotientPolyWeight,Bool.true_and]
    rw [H] at E
    change MvPolynomial.eval z (penultimateWeightSymbolic M t) = _ at E
    rw [eval_penultimateWeightSymbolic] at E
    simp only [E,quotientPolyWeight,Function.comp_apply,Bool.true_and]
  have hR : N.eRank.toNat+T.eRank.toNat = M.eRank.toNat := by
    have H := block_ranks_total M hG s x hs
    rw [sum_levels_centeredCut F hne hp s hs] at H
    exact H
  have HN : 1 ≤ N.eRank.toNat := centeredCut_first_chart_positive_rank M hN F hne s hs
  have hP (i : ℕ) (hi : i < N.eRank.toNat-1) : P.coeff i = 0 :=
    localQuotientPoly_coeff_zero_below_top N (canonicalBlock_ground M s x hs a) _
      (hz.comp (blockEnumeration_injective s s x hs a)) false (by simp) i (by omega)
  rw [e]
  split_ifs with hT
  · rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have H := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    have Hd : d = M.eRank.toNat-2 := rfl
    rw [hP _ (by omega),zero_mul]
  · have hQ (i : ℕ) (hi : i < T.eRank.toNat-1) : Q.coeff i = 0 :=
      localQuotientPoly_coeff_zero_below_top T (canonicalBlock_ground M s x hs b) _
        (hz.comp (blockEnumeration_injective s s x hs b)) true
        (fun _ => centeredCut_last_chart_no_coloops M hG hC F hp s hs) i (by omega)
    rw [show d=(N.eRank.toNat-1)+(T.eRank.toNat-1) by dsimp [d]; omega]
    exact coeff_mul_eq_first_supported P Q _ _ hP hQ

#print axioms cutQWeight_exact_product
#print axioms centeredCut_first_chart_positive_rank
#print axioms centeredCut_last_chart_no_coloops
end KiwiLean.Speyer.Structure.Cells
