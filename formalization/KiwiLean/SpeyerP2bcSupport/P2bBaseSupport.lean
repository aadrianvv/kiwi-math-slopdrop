module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerGreedyPrefix
public import KiwiLean.SpeyerP2bcSupport.BasePacking
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

noncomputable def subsetMass {E : Type*} [Fintype E] (v : E→ℝ) (X : Set E) : ℝ :=
  ∑ e, if e∈X then v e else 0

noncomputable def baseVector {E : Type*} (B : Set E) (i : E) : ℝ := if i∈B then 1 else 0

theorem subsetMass_baseVector {E : Type*} [Fintype E] (B X : Set E) :
    subsetMass (baseVector B) X = zCard (B∩X) := by
  classical
  have H (i : E) : (if i∈X then baseVector B i else 0) = if i∈B∩X then (1:ℝ) else 0 := by
    by_cases h : i∈X <;> simp [h,baseVector]
  simp only [subsetMass,H,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have K : (Finset.univ.filter (·∈B∩X) : Finset E)=(Set.toFinite (B∩X)).toFinset := by
    ext x; simp
  rw [K,zCard_ncard,Set.ncard_eq_toFinset_card (B∩X) (Set.toFinite _)]
  simp

private theorem prefix_mass_sum_range {n k : ℕ} (hk : k≤n) (s : FinOrder n) (v : Fin n→ℝ) :
    (∑ j ∈ Finset.range k, if h : j<n then v (s ⟨j,h⟩) else 0) =
      subsetMass v (orderPrefixSet s k) := by
  classical
  unfold subsetMass
  rw [←Finset.sum_filter]
  refine Finset.sum_bij (fun j hj => s ⟨j,(Finset.mem_range.mp hj).trans_le hk⟩) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [orderPrefixSet,atPos] using Finset.mem_range.mp hj⟩
  · intro j _ j' _ e
    exact congrArg Fin.val (s.injective e)
  · intro a ha
    have H : (s.symm a).val<k := (Finset.mem_filter.mp ha).2
    exact ⟨(s.symm a).val,Finset.mem_range.mpr H,by simp⟩
  · intro j hj
    simp [(Finset.mem_range.mp hj).trans_le hk]

/-- Every linear functional is bounded by an actual greedy basis on the
rank-inequality region of a full-ground matroid base polytope. -/
theorem rankRegion_greedy_support {n : ℕ} (M : Matroid (Fin n)) (hg : M.E=univ)
    (x w : Fin n→ℝ)
    (h : ∀ F, subsetMass x F ≤ zRank M F) (ht : subsetMass x univ=zRank M univ) :
    ∃ B, M.IsBase B ∧ (∑ i,w i*x i) ≤ ∑ i,w i*baseVector B i := by
  classical
  let s : FinOrder n := Tuple.sort (α:=ℝᵒᵈ) w
  have hs : Antitone (w ∘ s) := Tuple.monotone_sort (α:=ℝᵒᵈ) w
  let B := greedyPrefixSet M s n
  let y (i : Fin n) : ℝ := baseVector B i - x i
  let a (j : ℕ) : ℝ := if h : j<n then w (s ⟨j,h⟩) else 0
  let b (j : ℕ) : ℝ := if h : j<n then y (s ⟨j,h⟩) else 0
  have hb : M.IsBase B := greedyFullBase M s hg
  refine ⟨B,hb,?_⟩
  have p (k : ℕ) (hk : k≤n) : (∑ j∈Finset.range k,b j) =
      (zRank M (orderPrefixSet s k):ℝ)-subsetMass x (orderPrefixSet s k) := by
    rw [prefix_mass_sum_range hk s y]
    have T : subsetMass y (orderPrefixSet s k) =
        subsetMass (baseVector B) (orderPrefixSet s k) - subsetMass x (orderPrefixSet s k) := by
      unfold subsetMass
      rw [←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _=>by by_cases hi : i∈orderPrefixSet s k <;> simp [hi,y]
    rw [T,subsetMass_baseVector,←zRank_eq_zCard_of_basis (greedyFullBase_inter_prefix M s hg k hk)]
  have pn : ∑ j∈Finset.range n,b j=0 := by
    have H : orderPrefixSet s n=univ := by ext i; simp [orderPrefixSet,atPos]
    rw [p n le_rfl,H,ht,sub_self]
  have nb : 0≤∑ j∈Finset.range n,a j*b j := by
    have A := Finset.sum_range_by_parts a b n
    simp only [smul_eq_mul,pn,mul_zero,zero_sub] at A
    rw [A,neg_nonneg]
    apply Finset.sum_nonpos
    intro j hj
    have jn : j+1<n := by have H := Finset.mem_range.mp hj;omega
    have jn' : j<n := by omega
    have Q : a (j+1)≤a j := by
      simp only [a,dite_eq_left jn,dite_eq_left jn']
      exact hs (show (⟨j,jn'⟩ : Fin n) ≤ ⟨j+1,jn⟩ from by exact Nat.le_succ j)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr Q)
      (by rw [p (j+1) jn.le]; exact sub_nonneg.mpr (h _))
  have reindex : (∑ j∈Finset.range n,a j*b j) = ∑ i,w i*y i := by
    refine Finset.sum_bij (fun j hj=>s ⟨j,Finset.mem_range.mp hj⟩)
      (fun a _=>Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ he
      exact congrArg Fin.val (s.injective he)
    · intro i _
      exact ⟨(s.symm i).val,Finset.mem_range.mpr (s.symm i).isLt,by simp⟩
    · intro j hj
      simp [a,b,Finset.mem_range.mp hj]
  rw [reindex] at nb
  simp only [y,mul_sub,Finset.sum_sub_distrib,sub_nonneg] at nb
  exact nb

theorem rankRegion_greedy_support_full {E : Type*} [Fintype E] (M : Matroid E) (hg : M.E=univ)
    (x w : E→ℝ) (h : ∀ F, subsetMass x F ≤ zRank M F) (ht : subsetMass x univ=zRank M univ) :
    ∃ B, M.IsBase B ∧ (∑ i,w i*x i) ≤ ∑ i,w i*baseVector B i := by
  classical
  let f : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let N := M.comap f
  have g : N.E=univ := by ext i; simp [N,hg]
  have mass (S : Set (Fin (Fintype.card E))) :
      subsetMass (x ∘ f) S = subsetMass x (f '' S) := by
    unfold subsetMass
    rw [←f.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have rk (S : Set (Fin (Fintype.card E))) : zRank N S=zRank M (f '' S) := by
    simp [N,zRank]
  obtain ⟨B,hB,H⟩ := rankRegion_greedy_support N g (x ∘ f) (w ∘ f)
    (fun S=>by rw [mass,rk]; exact h _) (by rw [mass,rk,image_univ,f.surjective.range_eq]; exact ht)
  have hgB : M.IsBase (f '' B) := by
    have H := (comap_isBase_iff.mp hB).1
    have Hg : f '' (f ⁻¹' M.E) = M.E := image_preimage_eq_of_subset (by rw [f.surjective.range_eq]; exact subset_univ _)
    rwa [Hg,isBasis_ground_iff] at H
  refine ⟨f '' B,hgB,?_⟩
  rw [←f.sum_comp (fun i=>w i*x i),←f.sum_comp (fun i=>w i*baseVector (f '' B) i)]
  have EQ (i : Fin (Fintype.card E)) : baseVector (f '' B) (f i)=baseVector B i := by
    simp [baseVector]
  simpa only [Function.comp_apply,EQ] using H


#print axioms rankRegion_greedy_support_full
end KiwiLean.Speyer.Structure.Penultimate
