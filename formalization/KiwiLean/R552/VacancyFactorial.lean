import KiwiLean.R552.MesoscopicVacancies
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Falling factorial moments and the free-degree cutoff

The k-th moment is counted by marked k-element free sets. The next
mark sees the graph with these vertices deleted, and the expected
number of choices rises by at most one per earlier deletion.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)

theorem vacancyMean_mono {x : ℝ} (hx : 0 ≤ x) {S T : Finset V} (h : S ⊆ T) :
    vacancyMean G x S ≤ vacancyMean G x T := by
  simp only [vacancyMean_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun v _ _ => freeProbability_nonneg G hx {v}

theorem vacancyMean_after_deletions {x : ℝ} (hx : 0 ≤ x) (S A : Finset V) :
    vacancyMean (avoidVertices G A) x (S \ A) ≤ vacancyMean G x S + A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    let T := S \ insert a A
    let F := avoidVertices G A
    have hu : a ∉ T := by simp [T]
    have H := vacancyMean_one_deletion F hx T hu
    have he : avoidVertices F {a} = avoidVertices G (insert a A) := by
      dsimp [F]
      rw [avoidVertices_union]
      congr 1
      ext t; simp
    rw [he] at H
    have hQ : vacancyMean F x T ≤ vacancyMean F x (S \ A) :=
      vacancyMean_mono F hx (Finset.sdiff_subset_sdiff (Finset.Subset.rfl) (Finset.subset_insert a A))
    have hP := freeProbability_nonneg F hx {a}
    rw [Finset.card_insert_of_notMem ha,Nat.cast_succ]
    change vacancyMean (avoidVertices G (insert a A)) x T ≤ _
    linarith only [(abs_le.mp H).2,hQ,ih,hP]

omit [Fintype V] in
private theorem marked_subset_sum (S : Finset V) (k : ℕ) (f : Finset V → ℝ) :
    (∑ A ∈ S.powersetCard (k+1), ∑ _v ∈ A, f A) =
      ∑ B ∈ S.powersetCard k, ∑ v ∈ S \ B, f (insert v B) := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij (fun (p : Σ _ : Finset V, V) _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨A,v⟩ := p
    have ⟨hA,hv⟩ := Finset.mem_sigma.mp hp
    have ⟨hAS,hk⟩ := Finset.mem_powersetCard.mp hA
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hAS,by
        rw [Finset.card_erase_of_mem hv,hk,Nat.add_sub_cancel]⟩
    · exact Finset.mem_sdiff.mpr ⟨hAS hv,Finset.notMem_erase _ _⟩
  · intro p hp q hq h
    obtain ⟨A,u⟩ := p
    obtain ⟨B,v⟩ := q
    have hUV := congrArg (fun p : Σ _ : Finset V, V => p.2) h
    change u = v at hUV
    subst v
    have he := congrArg Sigma.fst h
    change A.erase u = B.erase u at he
    have hA := (Finset.mem_sigma.mp hp).2
    have hB := (Finset.mem_sigma.mp hq).2
    change u ∈ A at hA
    change u ∈ B at hB
    have hAB : A = B := (Finset.insert_erase hA).symm.trans
      ((congrArg (insert u) he).trans (Finset.insert_erase hB))
    subst B
    rfl
  · intro q hq
    obtain ⟨B,v⟩ := q
    have ⟨hB,hv⟩ := Finset.mem_sigma.mp hq
    have ⟨hBS,hk⟩ := Finset.mem_powersetCard.mp hB
    have ⟨hvS,hvB⟩ := Finset.mem_sdiff.mp hv
    refine ⟨⟨insert v B,v⟩,?_⟩
    refine ⟨Finset.mem_sigma.mpr ⟨?_,Finset.mem_insert_self _ _⟩,?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hvS,hBS⟩,by
        rw [Finset.card_insert_of_notMem hvB,hk]⟩
    · simp [Finset.erase_insert hvB]
  · intro p hp
    have hv := (Finset.mem_sigma.mp hp).2
    simp [Finset.insert_erase hv]

def vacancyFactorialMoment (x : ℝ) (S : Finset V) (k : ℕ) : ℝ :=
  (k.factorial:ℝ)*∑ A ∈ S.powersetCard k, freeProbability G x A

theorem vacancyFactorialMoment_zero {x : ℝ} (hx : 0 ≤ x) (S : Finset V) :
    vacancyFactorialMoment G x S 0 = 1 := by
  simp [vacancyFactorialMoment,freeProbability_empty G hx]

theorem vacancyFactorialMoment_succ {x : ℝ} (hx : 0 ≤ x) (S : Finset V) (k : ℕ) :
    vacancyFactorialMoment G x S (k+1) =
      (k.factorial:ℝ)*∑ A ∈ S.powersetCard k, freeProbability G x A *
        vacancyMean (avoidVertices G A) x (S \ A) := by
  have E := marked_subset_sum S k (freeProbability G x)
  have L : (∑ A ∈ S.powersetCard (k+1), ∑ _v ∈ A, freeProbability G x A) =
      ((k:ℝ)+1)*(∑ A ∈ S.powersetCard (k+1), freeProbability G x A) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have h := (Finset.mem_powersetCard.mp hA).2
    rw [Finset.sum_const,nsmul_eq_mul,h,Nat.cast_succ]
  unfold vacancyFactorialMoment
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm ((k:ℝ)+1),mul_assoc,← L,E]
  apply congrArg ((k.factorial:ℝ)* ·)
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [vacancyMean_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => freeProbability_insert_exact G hx A v

theorem vacancyFactorialMoment_bound {x R : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (S : Finset V)
    (hmean : vacancyMean G x S ≤ R) (k : ℕ) :
    vacancyFactorialMoment G x S k ≤ ∏ i ∈ Finset.range k, (R+(i:ℝ)) := by
  induction k with
  | zero => simp [vacancyFactorialMoment_zero G hx]
  | succ k ih =>
    rw [vacancyFactorialMoment_succ G hx,Finset.prod_range_succ]
    calc
      _ ≤ (k.factorial:ℝ)*∑ A ∈ S.powersetCard k, freeProbability G x A * (R+(k:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun A hA => ?_
        apply mul_le_mul_of_nonneg_left _ (freeProbability_nonneg G hx _)
        have h := vacancyMean_after_deletions G hx S A
        rw [(Finset.mem_powersetCard.mp hA).2] at h
        linarith only [h,hmean]
      _ = vacancyFactorialMoment G x S k*(R+(k:ℝ)) := by
        rw [← Finset.sum_mul,vacancyFactorialMoment,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)

private theorem free_subset_choose (S : Finset V) (M : Finset (Sym2 V)) (k : ℕ) :
    (∑ A ∈ S.powersetCard k, freeTest A M) = (((S∩free M).card).choose k : ℝ) := by
  simp only [freeTest,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [← Finset.card_powersetCard]
  apply congrArg (fun A : Finset (Finset V) => (A.card:ℝ))
  ext A
  simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_inter_iff]
  tauto

theorem vacancyFactorialMoment_eq (x : ℝ) (S : Finset V) (k : ℕ) :
    gibbsMean G x (fun M => ((S∩free M).card.descFactorial k : ℝ)) =
      vacancyFactorialMoment G x S k := by
  have E : (fun M : Finset (Sym2 V) => ((S∩free M).card.descFactorial k : ℝ)) =
      (fun M => (k.factorial:ℝ)*(∑ A ∈ S.powersetCard k, freeTest A M)) := by
    funext M
    rw [free_subset_choose,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [E,gibbsMean_const_mul,gibbsMean_sum,vacancyFactorialMoment]
  rfl

private theorem descFactorial_tail {τ : ℝ} (hτ : 0 < τ) (k n : ℕ) (hk : (k:ℝ) ≤ τ)
    (hn : 8*τ < (n:ℝ)) :
    (7*τ)^k ≤ (n.descFactorial k : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod,
    show (7*τ)^k = ∏ i ∈ Finset.range k, (7*τ) by simp]
  apply Finset.prod_le_prod₀ (by intro i hi; positivity)
  intro i hi
  have hiK : i < k := Finset.mem_range.mp hi
  have Hi : (i:ℝ) ≤ τ := (by exact_mod_cast hiK.le : (i:ℝ) ≤ k).trans hk
  have hin : i ≤ n := by exact_mod_cast (show (i:ℝ) ≤ n by linarith only [Hi,hn,hτ])
  rw [Nat.cast_sub hin]
  linarith only [Hi,hn]

/-- At each vertex (or any given subset) the tail for more than 8τ free
vertices is bounded by (3/7)^k for each integer k ≤ τ. -/
theorem vacancyCount_tail {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) (S : Finset V)
    (hmean : vacancyMean G x S ≤ 2*τ) (k : ℕ) (hk : (k:ℝ) ≤ τ) :
    gibbsMean G x (fun M => if 8*τ < ((S∩free M).card:ℝ) then 1 else 0) ≤ (3/7:ℝ)^k := by
  let c : ℝ := (7*τ)^k
  have hc : 0 < c := by dsimp [c]; positivity
  have hM := gibbsMean_mono G hx
    (f := fun M => if 8*τ < ((S∩free M).card:ℝ) then 1 else 0)
    (g := fun M => c⁻¹*((S∩free M).card.descFactorial k:ℝ)) (by
      intro M
      split
      · next h =>
          have H := mul_le_mul_of_nonneg_left
            (descFactorial_tail hτ k (S∩free M.1).card hk h) (inv_nonneg.mpr hc.le)
          rwa [inv_mul_cancel₀ hc.ne'] at H
      · positivity)
  rw [gibbsMean_const_mul,vacancyFactorialMoment_eq] at hM
  have HB : ∏ i ∈ Finset.range k, (2*τ+(i:ℝ)) ≤ (3*τ)^k := by
    rw [show (3*τ)^k = ∏ i ∈ Finset.range k, (3*τ) by simp]
    apply Finset.prod_le_prod₀ (by intro i hi; positivity)
    intro i hi
    have Hi : (i:ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    linarith only [Hi,hk]
  calc
    _ ≤ c⁻¹ * vacancyFactorialMoment G x S k := hM
    _ ≤ c⁻¹ * (3*τ)^k := mul_le_mul_of_nonneg_left
      ((vacancyFactorialMoment_bound G hx (by positivity) S hmean k).trans HB) (by positivity)
    _ = _ := by
      dsimp [c]
      rw [← inv_pow,← mul_pow]
      congr 1
      field_simp [hτ.ne']

#print axioms vacancyCount_tail

end KiwiLean.R552
