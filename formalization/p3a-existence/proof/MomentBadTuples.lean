import MomentPartitionsCover

namespace KiwiLean.P3a
open scoped BigOperators Classical

noncomputable def localMinimalWords {ι ν : Type*} [Fintype ν]
    (C : Finset ι) (f : ν→ℚ) : Finset (C→ν) :=
  Finset.univ.filter (fun t => minimalZeroSum (f∘t) Finset.univ)

noncomputable def signedBadWords {ι ν : Type*} [Fintype ι] [Fintype ν]
    (f : ν→ℚ) : Finset (ι→ν) :=
  Finset.univ.filter (fun x => (∑ i,f (x i))=0 ∧ ¬∃ B,partitionPairsFor f x B)

noncomputable def partitionMomentConstant (ι : Type*) [Fintype ι] (K : ℕ→ℝ) : ℝ :=
  ∑ B : Finset (Finset ι),∏ C∈B,K C.card

theorem finite_bad_word_mass_bound {ι ν : Type*} [Fintype ι] [Fintype ν]
    (f : ν→ℚ) (hf : ∀ i,f i≠0) (a : ν→ℝ) (ha : ∀ i,0≤a i) (K : ℕ→ℝ)
    (hK : ∀ k,0≤K k) (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hlocal : ∀ C : Finset ι,
      (∑ v∈localMinimalWords C f,∏ i,a (v i)) ≤
        K C.card * (if 3≤C.card then δ else 1)) :
    (∑ x∈signedBadWords (ι:=ι) f,∏ i,a (x i))≤δ*partitionMomentConstant ι K := by
  classical
  let R : Finset (Finset (Finset ι)) := Finset.univ.filter (fun B =>
    B.biUnion id=Finset.univ ∧ (B : Set (Finset ι)).PairwiseDisjoint id ∧ ∃ C∈B,3≤C.card)
  let V (B : Finset (Finset ι)) : Finset (ι→ν) :=
    Finset.univ.filter (fun x => ∀ C∈B,minimalZeroSum (f∘x) C)
  have hc (x : ι→ν) (hx : x∈signedBadWords (ι:=ι) f) : ∃ B∈R,x∈V B := by
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨B,hB,hC⟩ := bad_zero_sum_has_large_block_partition f hf x h₁ h₂
    exact ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB.1,hB.2.1,hC⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB.2.2⟩⟩
  have H := finite_cover_sum_le_sum_sums R V (signedBadWords f) hc (fun x => ∏ i,a (x i))
    (fun x => Finset.prod_nonneg (fun _ _ => ha _))
  have HH (B : Finset (Finset ι)) (hB : B∈R) :
      (∑ x∈V B,∏ i,a (x i)) ≤ δ*∏ C∈B,K C.card := by
    obtain ⟨h₁,h₂,C,hC,hlarge⟩ := (Finset.mem_filter.mp hB).2
    have Hf := finite_partition_factorization B h₁ h₂ (fun C => localMinimalWords C.val f) a
    have he (x : ι→ν) : (∀ C : B,(fun i : (↑C:Finset ι) => x i.val)∈localMinimalWords C.val f) ↔
        (∀ C∈B,minimalZeroSum (f∘x) C) := by
      simp only [localMinimalWords,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h C hC
        exact (minimal_zero_sum_restrict_iff f x C).mpr (h ⟨C,hC⟩)
      · intro h C
        exact (minimal_zero_sum_restrict_iff f x C.val).mp (h C.val C.property)
    simp_rw [he] at Hf
    rw [←Finset.sum_filter] at Hf
    change (∑ x∈V B,∏ i,a (x i))=_ at Hf
    rw [Hf]
    let t (C : B) : ℝ := if 3≤C.val.card then δ else 1
    have ht (C : B) : 0≤t C := by dsimp [t]; split <;> positivity
    have ht1 (C : B) : t C≤1 := by dsimp [t]; split; exact hδ1; exact le_rfl
    calc
      _ ≤ ∏ C : B,K C.val.card*t C :=
        Finset.prod_le_prod₀ (fun C _ => Finset.sum_nonneg (fun v _ => Finset.prod_nonneg (fun _ _ => ha _)))
          (fun C _ => hlocal C.val)
      _ = (∏ C : B,K C.val.card)*∏ C : B,t C := Finset.prod_mul_distrib
      _ ≤ (∏ C : B,K C.val.card)*δ := by
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun C _ => hK C.val.card))
        let c : B := ⟨C,hC⟩
        have htc : t c=δ := ite_eq_left hlarge
        rw [←Finset.mul_prod_erase Finset.univ t (Finset.mem_univ c),htc]
        apply mul_le_of_le_one_right hδ
        exact Finset.prod_le_one₀ (fun j _ => ht j) (fun j _ => ht1 j)
      _ = _ := by
        rw [mul_comm]
        congr 1
        exact Finset.prod_attach B (fun C => K C.card)
  calc
    _ ≤ _ := H
    _ ≤ ∑ B∈R,δ*∏ C∈B,K C.card := Finset.sum_le_sum HH
    _ ≤ _ := by
      rw [←Finset.mul_sum,partitionMomentConstant]
      apply mul_le_mul_of_nonneg_left _ hδ
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun B _ _ => Finset.prod_nonneg (fun _ _ => hK _))

#print axioms finite_bad_word_mass_bound
end KiwiLean.P3a
