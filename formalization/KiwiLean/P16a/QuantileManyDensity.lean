module

public import KiwiLean.P16a.QuantileManyRecord

/-! Pigeonhole first the dyadic intervals, then the cofactor. Each
coordinate interval has length equal to its lower endpoint, so the
number of cofactors times the size of the product is at most n. -/
@[expose] public section
namespace KiwiLean.P16a.QuantileMany
open Finset Real

variable {n h : ℕ} {A : Finset ℕ} {X δ : ℝ} {p : ℕ → Fin h → ℕ} {u : ℕ → ℕ}

private lemma common {κ : Type} [DecidableEq κ] (hA : A.Nonempty)
    (f : ℕ → κ) (T : Finset κ) (hf : ∀ i ∈ A, f i ∈ T) :
    ∃ r ∈ A, A.card ≤ (A.filter fun i => f i = f r).card * T.card := by
  let B := A.image f
  obtain ⟨q,hq,hm⟩ := B.exists_max_image (fun z => (A.filter fun i => f i = z).card)
    (hA.image f)
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  have hc : A.card ≤ (A.filter fun i => f i = f r).card * B.card :=
    card_le_mul_card_image_of_maps_to (fun i hi => mem_image_of_mem f hi) _ hm
  exact ⟨r,hr,hc.trans (Nat.mul_le_mul_left _ (card_le_card (image_subset_iff.mpr hf)))⟩

private lemma bins (hn : 1 ≤ log n) : ((Nat.log 2 n+1:ℕ):ℝ) ≤ 4*log n := by
  have hn' : 0 < (n:ℝ) := by
    by_cases hz : n = 0
    · norm_num [hz] at hn
    positivity
  have hu : (2:ℝ)^Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.cast_pos.mp hn').ne'
  have hl := log_le_log (by positivity) hu
  rw [Real.log_pow] at hl
  have ht := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  push_cast
  linarith only [hn,hl,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]

private lemma dyadic (hn : 1 ≤ log n) (hA : A ⊆ Icc 1 n) (hδ : 0 < δ)
    (ha : δ * (4*log n)^h * n ≤ A.card)
    (ht : ∀ x ∈ A, Record x (u x) (p x) X) :
    ∃ (B : Finset ℕ) (D : Fin h → ℕ), B ⊆ A ∧ δ * n ≤ B.card ∧
      (∀ i, 0 < D i ∧ X/2 ≤ D i) ∧ ∀ x ∈ B, ∀ i, p x i ∈ Ico (D i) (2*D i) := by
  have hn' : 0 < (n:ℝ) := by
    by_cases hz : n = 0
    · norm_num [hz] at hn
    positivity
  have hl : 0 < log n := by linarith
  have hne := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) ha))
  let K := Nat.log 2 n+1
  let T := Fintype.piFinset (fun _ : Fin h => range K)
  let f (x : ℕ) (i : Fin h) := Nat.log 2 (p x i)
  have hf (x) (hx : x ∈ A) : f x ∈ T := by
    refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_iff.mpr ?_)
    exact Nat.log_mono_right ((Nat.le_of_mem_primeFactors ((ht x hx).prime i)).trans
      (mem_Icc.mp (hA hx)).2)
  obtain ⟨r,hr,hc⟩ := common hne f T hf
  let B := A.filter fun x => f x = f r
  let D (i : Fin h) := 2^f r i
  have hp (x) (hx : x ∈ B) (i) : p x i ∈ Ico (D i) (2*D i) := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    unfold D
    rw [← he,← pow_succ']
    exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (Nat.prime_of_mem_primeFactors
      ((ht x hx).prime i)).ne_zero,Nat.lt_pow_succ_log_self (by decide) _⟩
  refine ⟨B,D,filter_subset _ _,?_,?_,hp⟩
  · have hu : (T.card:ℝ) ≤ (4*log n)^h := by
      simp only [T,Fintype.card_piFinset,card_range,prod_const,card_univ,
        Fintype.card_fin,Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (bins hn) _
    have hv := (Nat.cast_le (α := ℝ)).mpr hc
    rw [Nat.cast_mul] at hv
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (4*log n)^h)).mp
    rw [mul_right_comm]
    exact ha.trans (hv.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)))
  · intro i
    have hu := (mem_Ico.mp (hp r (mem_filter.mpr ⟨hr,rfl⟩) i)).2
    have hv : (p r i:ℝ) < 2*(D i:ℝ) := by exact_mod_cast hu
    exact ⟨by unfold D; positivity,by linarith only [hv,(ht r hr).large i]⟩

private lemma same_cofactor {D : Fin h → ℕ} (hA : A ⊆ Icc 1 n)
    (ha : δ*n ≤ A.card) (hne : A.Nonempty)
    (ht : ∀ x ∈ A, Record x (u x) (p x) X)
    (hd : ∀ i, 0 < D i)
    (hp : ∀ x ∈ A, ∀ i, p x i ∈ Ico (D i) (2*D i)) :
    ∃ (B : Finset ℕ) (v : ℕ), B ⊆ A ∧ (∀ x ∈ B, Record x v (p x) X) ∧
      δ * (∏ i, (D i:ℝ)) ≤ B.card := by
  let d := ∏ i, D i
  have hd' : 0 < d := prod_pos fun i _ => hd i
  have hu (x) (hx : x ∈ A) : u x ∈ Icc 1 (n/d) := by
    refine mem_Icc.mpr ⟨(ht x hx).pos,(Nat.le_div_iff_mul_le hd').mpr ?_⟩
    exact (Nat.mul_le_mul_left _ (prod_le_prod (fun i _ => (mem_Ico.mp (hp x hx i)).1))).trans
      ((ht x hx).value.le.trans (mem_Icc.mp (hA hx)).2)
  obtain ⟨r,hr,hc⟩ := common hne u _ hu
  let B := A.filter fun x => u x = u r
  refine ⟨B,u r,filter_subset _ _,?_,?_⟩
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    exact ht x hx
  · rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
    have hu : A.card*d ≤ B.card*n :=
      (Nat.mul_le_mul_right d hc).trans (by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self n d))
    have hv := (Nat.cast_le (α := ℝ)).mpr hu
    rw [Nat.cast_mul,Nat.cast_mul] at hv
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (le_trans (mem_Icc.mp (hA hr)).1 (mem_Icc.mp (hA hr)).2)
    apply (mul_le_mul_iff_left₀ hn).mp
    rw [← Nat.cast_prod,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg d)).trans hv

/-- A common cofactor and dyadic intervals give a tuple set of density δ. -/
theorem density (hn : 1 ≤ log n) (hA : A ⊆ Icc 1 n) (hδ : 0 < δ)
    (ha : δ * (4*log n)^h * n ≤ A.card)
    (ht : ∀ x ∈ A, Record x (u x) (p x) X) :
    ∃ (B : Finset ℕ) (v : ℕ) (S : Fin h → Finset ℕ), B ⊆ A ∧
      (∀ x ∈ B, Record x v (p x) X) ∧
      (∀ i, (S i).Nonempty) ∧ (∀ i, X/2 ≤ (S i).card) ∧
      B.image p ⊆ Fintype.piFinset S ∧
      δ ≤ ((B.image p).card:ℝ)/(∏ i, ((S i).card:ℝ)) := by
  obtain ⟨C,D,hC,hc,hd,hp⟩ := dyadic hn hA hδ ha ht
  have hn' : 0 < (n:ℝ) := by
    by_cases hz : n = 0
    · norm_num [hz] at hn
    positivity
  have hne := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (lt_of_lt_of_le (by positivity) hc))
  obtain ⟨B,v,hB,hv,hcard⟩ := same_cofactor (hC.trans hA) hc hne
    (fun x hx => ht x (hC hx)) (fun i => (hd i).1) hp
  let S (i) := Ico (D i) (2*D i)
  have he (i) : (S i).card = D i := by simp [S,Nat.card_Ico,two_mul]
  have hi : Set.InjOn p B := by
    intro x hx y hy he
    rw [← (hv x hx).value,← (hv y hy).value,he]
  refine ⟨B,v,S,hB.trans hC,hv,fun i => card_pos.mp (by rw [he]; exact (hd i).1),
    fun i => by rw [he]; exact (hd i).2,?_,?_⟩
  · exact image_subset_iff.mpr fun x hx => Fintype.mem_piFinset.mpr (hp x (hB hx))
  · simp only [he,card_image_of_injOn hi]
    exact (le_div_iff₀ (prod_pos fun i _ => Nat.cast_pos.mpr (hd i).1)).mpr hcard

end KiwiLean.P16a.QuantileMany
