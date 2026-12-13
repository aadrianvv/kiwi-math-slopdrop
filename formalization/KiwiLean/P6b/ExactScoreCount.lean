import KiwiLean.P6b.ExactMaximumScores
import KiwiLean.P6b.ExactParallelMinimum

/-! Each ordered size vector carries at most one numerical score per
objective, even with ties for the least pair and many allowed pivots.
The number of scores is polynomial in n for every fixed k. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

variable {k n : ℕ}

theorem least_pair_unique {m : Fin k → ℕ} {a b i j : Fin k}
    (hab : a ≠ b) (hba : m b ≤ m a) (hp : LeastPair m (m a) (m b))
    (hij : i ≠ j) (hji : m j ≤ m i) (hq : LeastPair m (m i) (m j)) :
    m a = m i ∧ m b = m j := by
  have hh := hp i j hij
  have hh' := hq a b hab
  rw [min_eq_right hji,max_eq_left hji] at hh
  rw [min_eq_right hba,max_eq_left hba] at hh'
  exact ⟨hh.2.antisymm hh'.2,hh.1.antisymm hh'.1⟩

private def keyed (M : ℕ) (A : (Fin k → ℕ) → ℕ → ℝ)
    (B : (Fin k → ℕ) → ℕ → ℕ → ℕ → ℝ) (m : Fin k → ℕ) (x : ℝ) : Prop :=
  (∃ h : ℕ, crossCount m + h = M ∧ x = A m h) ∨
    ∃ (a b : Fin k) (d : ℕ), a ≠ b ∧ m b ≤ m a ∧ LeastPair m (m a) (m b) ∧
      1 ≤ d ∧ crossCount m = M + d ∧ x = B m (m a) (m b) d

private theorem keyed_unique {M : ℕ} {A : (Fin k → ℕ) → ℕ → ℝ}
    {B : (Fin k → ℕ) → ℕ → ℕ → ℕ → ℝ} {m : Fin k → ℕ} {x y : ℝ}
    (hx : keyed M A B m x) (hy : keyed M A B m y) : x = y := by
  rcases hx with ⟨h,hh,rfl⟩|⟨a,b,d,hab,hba,hp,hd,he,rfl⟩ <;>
    rcases hy with ⟨g,hg,rfl⟩|⟨i,j,r,hij,hji,hq,hr,hf,rfl⟩
  · rw [show h = g by omega]
  · omega
  · omega
  · obtain ⟨h₁,h₂⟩ := least_pair_unique hab hba hp hij hji hq
    rw [h₁,h₂,show d = r by omega]

private theorem count_keys (M : ℕ) (A : (Fin k → ℕ) → ℕ → ℝ)
    (B : (Fin k → ℕ) → ℕ → ℕ → ℕ → ℝ) {S : Set ℝ}
    (h : ∀ x ∈ S, ∃ m : Fin k → ℕ, (∑ i, m i) = n ∧ keyed M A B m x) :
    S.Finite ∧ S.ncard ≤ (n+1)^k := by
  classical
  choose m hs hm using (fun x : S ↦ h x.val x.property)
  have hl (x : S) (i : Fin k) : m x i ≤ n :=
    (single_le_sum (f := m x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq (hs x)
  let key (x : S) (i : Fin k) : Fin (n+1) := ⟨m x i,Nat.lt_succ_of_le (hl x i)⟩
  have hi : Function.Injective key := by
    intro x y he
    have hh : m x = m y := funext fun i ↦ congrArg Fin.val (congrFun he i)
    apply Subtype.ext
    have hx := hm x
    rw [hh] at hx
    exact keyed_unique hx (hm y)
  have hf := Finite.of_injective key hi
  refine ⟨Set.finite_coe_iff.mp hf,?_⟩
  have hh := Nat.card_le_card_of_injective key hi
  rwa [Nat.card_coe_set_eq,Nat.card_fun,Nat.card_fin,Nat.card_fin] at hh

theorem maximum_score_count (k : ℕ) (p : ℝ) (n : ℕ) :
    (maximumScores k p n).Finite ∧ (maximumScores k p n).ncard ≤ (n+1)^k := by
  apply count_keys (targetEdges p n) (fun m h ↦ layerBase m/((h:ℝ)+1))
    (fun m s t d ↦ layerBase m*(1+starGain s t d))
  rintro x ⟨m,_,hs,h⟩
  refine ⟨m,hs,?_⟩
  rcases h with ⟨_,r,_,he,hv⟩|⟨a,b,d,hab,hba,hp,hd,_,he,hv⟩
  · exact .inl ⟨r,he,hv⟩
  · exact .inr ⟨a,b,d,hab,hba,hp,hd,he,hv⟩

theorem minimum_score_count (k : ℕ) (p : ℝ) (n : ℕ) :
    (minimumScores k p n).Finite ∧ (minimumScores k p n).ncard ≤ (n+1)^k := by
  apply count_keys (targetEdges p n) (fun m h ↦ ((h:ℝ)+1)*chainBase m n)
    (fun m s t d ↦ chainBase m n*(1-violation s t d))
  rintro x (⟨m,_,hs,h⟩|⟨m,_,r,_,hs,_,_,he,hv⟩)
  · refine ⟨m,hs,?_⟩
    rcases h with ⟨he,hv⟩|⟨a,b,d,hab,hba,hp,hd,_,he,hv⟩
    · exact .inl ⟨0,he,by simp [hv]⟩
    · exact .inr ⟨a,b,d,hab,hba,hp,hd,he,hv⟩
  · exact ⟨m,hs,.inl ⟨r,he,hv⟩⟩

#print axioms maximum_score_count
#print axioms minimum_score_count
end
end KiwiLean.P6b.Exact
