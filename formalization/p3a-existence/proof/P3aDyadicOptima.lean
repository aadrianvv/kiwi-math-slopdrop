import P3aDyadicUpper
import P3aDyadicEquality
import P3aOnsetShift

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
open KiwiLean.FlagshipP3aOnset

private theorem dyadic_one : ∃ i₀ : ↥dyadicExponents, dyadicWeights i₀=1 ∧
    ∀ i≠i₀,1<dyadicWeights i := by decide

private theorem dyadic_sum : (∑ i,dyadicWeights i) = 35 := by
  change (∑ i : ↥dyadicExponents, (2:ℕ)^i.val) = 35
  rw [Finset.univ_eq_attach, Finset.sum_attach]
  decide

theorem dyadic_example_normalized (L₀ : List ℕ) (c : ℕ) (hc : 0<c)
    (hval : c.factorization 2≤4) (hcL : c = 2^L₀.length)
    (hw : BooleanCover L₀)
    (hselect : ∀ L : List ℕ, L.length=c.factorization 2 → L.Pairwise (·≤·) →
      BooleanCover L → cost L≤cost L₀ → L=L₀) :
    ∃ B : Set ℕ, 0∈B ∧
      (∀ n≥cost L₀,repCount dyadicWeights B n=c) ∧
      (∀ A : Set ℕ, 0∈A → ∀ N, (∀ n≥N,repCount dyadicWeights A n=c) → cost L₀≤N) ∧
      ∀ A : Set ℕ, 0∈A → (∀ n≥cost L₀,repCount dyadicWeights A n=c) → A=B := by
  obtain ⟨B,hB,hBl⟩ := dyadic_list_realization L₀ hw
  have hb (n : ℕ) (hn : cost L₀≤n) : repCount dyadicWeights B n=c :=
    ((hBl n).mpr hn).trans hcL.symm
  have lb (A : Set ℕ) (hA : 0∈A) (N : ℕ) (hn : ∀ n≥N,repCount dyadicWeights A n=c) :
      cost L₀≤N := by
    by_cases hlt : cost L₀≤N
    · exact hlt
    · obtain ⟨L,_,_,R,D,M,hl,hbL,hlen,hRcost,hRQ,hQN,_⟩ := dyadic_actual_cover hA hc hval hn
      have hls : L.Pairwise (·≤·) := by rw [hl]; apply profileList_pairwise
      have he := hselect L hlen hls hbL (by omega)
      rw [he] at hRcost
      omega
  let Q₀ : ℤ[X] := ((↑L₀ : Multiset ℕ).map (fun t => cyclotomic (2^(t+1)) ℤ)).prod
  have sameQ (A : Set ℕ) (hA : 0∈A) (hAc : ∀ n≥cost L₀,repCount dyadicWeights A n=c) :
      (1-PowerSeries.X)*(∏ i,PowerSeries.expand (dyadicWeights i) (dyadicWeights_pos i).ne'
        (characteristicSeries A)) = (Q₀:ℤ⟦X⟧) := by
    obtain ⟨L,Q,U,R,D,M,hl,hbL,hlen,hRcost,hRQ,hQN,hQ1,hQ,hQU,hU,hD,hR⟩ :=
      dyadic_actual_cover hA hc hval hAc
    have hls : L.Pairwise (·≤·) := by rw [hl]; apply profileList_pairwise
    have he := hselect L hlen hls hbL (by omega)
    have hdeg : Q.natDegree=cost (profileList M (fun t => D.count (2^(t+1)))) := by rw [←hl]; rw [he] at hRcost ⊢; omega
    have hnz : Q≠0 := by intro h; rw [h,Polynomial.eval_zero] at hQ1; exact hc.ne' (by exact_mod_cast hQ1.symm)
    have hEq := dyadic_eq_numerator hnz hQU hU hD hR hdeg
    rw [←hl,he] at hEq
    exact hQ.trans (congrArg (fun P : ℤ[X] => (P:ℤ⟦X⟧)) hEq)
  refine ⟨B,hB,hb,lb,?_⟩
  intro A hA hAc
  obtain ⟨i₀,hi,ho⟩ := dyadic_one
  exact normalized_sets_same_weighted_numerator dyadicWeights dyadicWeights_pos i₀ hi ho A B
    hA hB Q₀ (sameQ A hA hAc) (sameQ B hB hb)

/-- Exact positive-integer onset, with a unique minimizing set. -/
def DyadicPositiveOptimum (c N : ℕ) : Prop :=
  (∃! A : Set ℕ, (∀ a∈A,0<a) ∧ ∀ n≥N,repCount dyadicWeights A n=c) ∧
  ∀ (A : Set ℕ) (M : ℕ), (∀ a∈A,0<a) → (∀ n≥M,repCount dyadicWeights A n=c) → N≤M

theorem dyadic_example_positive (L : List ℕ) (c : ℕ) (hc : 0<c)
    (hval : c.factorization 2≤4) (hcL : c = 2^L.length)
    (hw : BooleanCover L)
    (hselect : ∀ T : List ℕ, T.length=c.factorization 2 → T.Pairwise (·≤·) →
      BooleanCover T → cost T≤cost L → T=L) :
    DyadicPositiveOptimum c (cost L+35) := by
  obtain ⟨B,hB,hcount,hlb,huniq⟩ := dyadic_example_normalized L c hc hval hcL hw hselect
  have reduce (A : Set ℕ) (N : ℕ) (ha : ∀ a∈A,0<a)
      (hn : ∀ n≥N,repCount dyadicWeights A n=c) :
      ∃ (a : ℕ) (C : Set ℕ), 0<a ∧ 0∈C ∧ (fun x : ℕ => x+a) '' C=A ∧
        cost L+a*35≤N ∧ ∀ n≥N-a*35,repCount dyadicWeights C n=c := by
    have hex := (infinite_of_eventual_positive hc hn).nonempty
    let a := Nat.find hex
    have haA : a∈A := Nat.find_spec hex
    let C : Set ℕ := {x | x+a∈A}
    have hC : 0∈C := by simpa [C] using haA
    have hAC : (fun x : ℕ => x+a) '' C = A := by
      ext t
      constructor
      · rintro ⟨x,hx,rfl⟩; exact hx
      · intro ht
        have hle : a≤t := Nat.find_min' hex ht
        exact ⟨t-a,by simpa [C,Nat.sub_add_cancel hle] using ht,Nat.sub_add_cancel hle⟩
    rw [←hAC] at hn
    obtain ⟨hN,hS⟩ := (translated_onset_iff dyadicWeights C a N c hc).mp hn
    rw [dyadic_sum] at hN hS
    have hlow := hlb C hC _ hS
    exact ⟨a,C,ha a haA,hC,hAC,by omega,hS⟩
  let B₁ := (fun x : ℕ => x+1) '' B
  have hb₁ : ∀ a∈B₁,0<a := by rintro _ ⟨x,_,rfl⟩; exact Nat.succ_pos x
  have hc₁ : ∀ n≥cost L+35,repCount dyadicWeights B₁ n=c := by
    apply (translated_onset_iff dyadicWeights B 1 (cost L+35) c hc).mpr
    rw [dyadic_sum,one_mul]
    exact ⟨by omega,by simpa only [Nat.add_sub_cancel] using hcount⟩
  refine ⟨⟨B₁,⟨hb₁,hc₁⟩,?_⟩,?_⟩
  · intro A h
    obtain ⟨a,C,ha,hC,hCA,hle,hcC⟩ := reduce A (cost L+35) h.1 h.2
    have h1 : a=1 := by omega
    subst a
    have hCb : C=B := huniq C hC (by simpa using hcC)
    exact hCA.symm.trans (by rw [hCb])
  · intro A M ha hcM
    obtain ⟨a,_,ha,_,_,hl,_⟩ := reduce A M ha hcM
    omega

private theorem factorization_two_pow (e : ℕ) : (2^e : ℕ).factorization 2=e := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,Nat.Prime.factorization_self Nat.prime_two]
  simp

theorem dyadic_positive_optimum_four : DyadicPositiveOptimum 4 101 := by
  exact dyadic_example_positive [1,6] 4 (by decide) (show (2^2 : ℕ).factorization 2≤4 by rw [factorization_two_pow]; decide) (by decide) witness_two.1
    (by intro L h; exact dyadic_select_2 (h.trans (factorization_two_pow 2)))

theorem dyadic_positive_optimum_eight : DyadicPositiveOptimum 8 331 := by
  exact dyadic_example_positive [3,5,8] 8 (by decide) (show (2^3 : ℕ).factorization 2≤4 by rw [factorization_two_pow]; decide) (by decide) witness_three.1
    (by intro L h; exact dyadic_select_3 (h.trans (factorization_two_pow 3)))

theorem dyadic_positive_optimum_sixteen : DyadicPositiveOptimum 16 201 := by
  exact dyadic_example_positive [1,2,5,7] 16 (by decide) (show (2^4 : ℕ).factorization 2≤4 by rw [factorization_two_pow]) (by decide) witness_four.1
    (by intro L h; exact dyadic_select_4 (h.trans (factorization_two_pow 4)))

#print axioms dyadic_positive_optimum_four
#print axioms dyadic_positive_optimum_eight
#print axioms dyadic_positive_optimum_sixteen
end KiwiLean.P3a
