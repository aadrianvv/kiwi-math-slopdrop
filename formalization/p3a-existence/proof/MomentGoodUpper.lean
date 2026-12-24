import MomentPairUpper

namespace KiwiLean.P3a
open scoped BigOperators Classical

noncomputable def signedGoodWords {ι ν : Type*} [Fintype ι] [Fintype ν]
    (f : ν→ℚ) : Finset (ι→ν) :=
  Finset.univ.filter (fun x => ∃ B,partitionPairsFor f x B)

theorem finite_good_word_mass_bound {ι ν : Type*} [Fintype ι] [Fintype ν]
    (q : ℕ) (hq : Fintype.card ι=2*q)
    (neg : ν≃ν) (f : ν→ℚ) (hf : Function.Injective f) (hn : ∀ i,f (neg i)=-f i)
    (a : ν→ℝ) (ha : ∀ i,0≤a i) (han : ∀ i,a (neg i)=a i)
    (M : ℝ) (hM : ∑ i,(a i)^2≤M) (hM0 : 0≤M) :
    (∑ x∈signedGoodWords (ι:=ι) f,∏ i,a (x i))≤
      ((Fintype.card (Finset (Finset ι)) : ℕ):ℝ)*M^q := by
  classical
  let R : Finset (Finset (Finset ι)) := Finset.univ.filter (fun B =>
    B.biUnion id=Finset.univ ∧ (B : Set (Finset ι)).PairwiseDisjoint id ∧ ∀ C∈B,C.card=2)
  let V (B : Finset (Finset ι)) : Finset (ι→ν) :=
    Finset.univ.filter (fun x => ∀ C∈B,minimalZeroSum (f∘x) C)
  have hc (x : ι→ν) (hx : x∈signedGoodWords f) : ∃ B∈R,x∈V B := by
    obtain ⟨B,hB⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB.1.1,hB.1.2.1,hB.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB.1.2.2⟩⟩
  have H := finite_cover_sum_le_sum_sums R V (signedGoodWords f) hc (fun x => ∏ i,a (x i))
    (fun x => Finset.prod_nonneg (fun _ _ => ha _))
  have HH (B : Finset (Finset ι)) (hB : B∈R) :
      (∑ x∈V B,∏ i,a (x i)) ≤ M^q := by
    obtain ⟨h₁,h₂,hC⟩ := (Finset.mem_filter.mp hB).2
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
    have hc := cardinal_pairs_partition B h₁ h₂ hC
    have hc' : B.card=q := by omega
    calc
      _ ≤ ∏ _C : B,M :=
        Finset.prod_le_prod₀ (fun C _ => Finset.sum_nonneg (fun v _ => Finset.prod_nonneg (fun _ _ => ha _)))
          (fun C _ => (pair_local_mass_le C.val (hC C.val C.property) neg f hf hn a han).trans hM)
      _ = _ := by simp [hc']
  calc
    _ ≤ _ := H
    _ ≤ ∑ _B∈R,M^q := Finset.sum_le_sum HH
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ R) (pow_nonneg hM0 _)

#print axioms finite_good_word_mass_bound
end KiwiLean.P3a
