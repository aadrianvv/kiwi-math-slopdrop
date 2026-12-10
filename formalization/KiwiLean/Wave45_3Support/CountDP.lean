import KiwiLean.Wave45_3Support.Partition

namespace KiwiLean.Wave45_3

variable {n : ℕ} {c : Fin n}
open Finset Function

section DynamicProgram
open scoped BigOperators

def GoodPrefix (M : ℕ) (L U : ℕ → ℕ) (a : ℕ) (t : Fin (M+1)) :=
  {g : Fin (a+1) → Fin (M+1) // Monotone g ∧
    (∀ i, L i.val ≤ (g i).val ∧ (g i).val ≤ U i.val) ∧ g (Fin.last a) = t}

def dp (M : ℕ) (L U : ℕ → ℕ) : ℕ → Fin (M+1) → ℕ
  | 0, t => if L 0 ≤ t.val ∧ t.val ≤ U 0 then 1 else 0
  | a+1, t =>
    if L (a+1) ≤ t.val ∧ t.val ≤ U (a+1) then
      ∑ s ∈ Finset.Iic t, dp M L U a s
    else 0

def prefixEquiv {M a : ℕ} {L U : ℕ → ℕ} {t : Fin (M+1)}
    (ht : L (a+1) ≤ t.val ∧ t.val ≤ U (a+1)) :
    GoodPrefix M L U (a+1) t ≃
      Σ s : ↥(Finset.Iic t), GoodPrefix M L U a s.val where
  toFun g :=
    let s := g.val (Fin.last a).castSucc
    ⟨⟨s,Finset.mem_Iic.mpr (g.property.2.2 ▸ g.property.1 (Fin.le_last _))⟩,
      ⟨fun i => g.val i.castSucc,
        (fun _ _ h => g.property.1 (Fin.castSucc_le_castSucc_iff.mpr h)),
        fun i => g.property.2.1 i.castSucc, rfl⟩⟩
  invFun v :=
    ⟨Fin.snoc v.2.val t, by
      refine ⟨?_,?_,Fin.snoc_last _ _⟩
      · intro i j hij
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩|rfl <;>
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩|rfl
        · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
          exact v.2.property.1 (Fin.castSucc_le_castSucc_iff.mp hij)
        · rw [Fin.snoc_castSucc,Fin.snoc_last]
          exact (v.2.property.1 (Fin.le_last i)).trans
            (by rw [v.2.property.2.2]; exact Finset.mem_Iic.mp v.1.property)
        · have hh := le_antisymm hij (Fin.le_last j.castSucc)
          exact ((Fin.castSucc_lt_last j).ne hh.symm).elim
        · rfl
      · intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩|rfl
        · rw [Fin.snoc_castSucc]
          exact v.2.property.2.1 i
        · rw [Fin.snoc_last]
          exact ht⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩|rfl
    · dsimp only
      rw [Fin.snoc_castSucc]
    · dsimp only
      rw [Fin.snoc_last,g.property.2.2]
  right_inv v := by
    let w : Fin (a+1+1) → Fin (M+1) := Fin.snoc v.2.val t
    have h : w ((Fin.last a).castSucc) = v.1.val :=
      (Fin.snoc_castSucc _ _ _).trans v.2.property.2.2
    have hp : (⟨w ((Fin.last a).castSucc), by
      rw [h]; exact v.1.property⟩ : ↥(Finset.Iic t)) = v.1 := Subtype.ext h
    apply Sigma.ext hp
    cases v with
    | mk s g =>
      refine (Subtype.heq_iff_coe_eq (fun k => ?_)).mpr ?_
      · unfold GoodPrefix at *
        dsimp only
        rw [Fin.snoc_castSucc, g.property.2.2]
      · funext i
        dsimp only
        rw [Fin.snoc_castSucc]

theorem dp_correct (M : ℕ) (L U : ℕ → ℕ) (a : ℕ) (t : Fin (M+1)) :
    Nat.card (GoodPrefix M L U a t) = dp M L U a t := by
  induction a generalizing t with
  | zero =>
    rw [dp]
    by_cases h : L 0 ≤ t.val ∧ t.val ≤ U 0
    · rw [ite_eq_left h]
      let g : GoodPrefix M L U 0 t :=
        ⟨fun _ => t,fun _ _ _ => le_rfl,fun i => by
          have hi := i.isLt
          have h0 : i.val = 0 := by omega
          rw [h0]; exact h,rfl⟩
      have hh : Subsingleton (GoodPrefix M L U 0 t) := ⟨fun f v => by
        apply Subtype.ext
        funext i
        have hi := i.isLt
        have h0 : i = Fin.last 0 := Fin.ext (by omega)
        rw [h0,f.property.2.2,v.property.2.2]⟩
      exact Nat.card_of_subsingleton g
    · rw [ite_eq_right h]
      exact Nat.card_eq_zero.mpr (Or.inl ⟨fun g => h (by
        have hs := g.property.2.1 (Fin.last 0)
        rw [g.property.2.2] at hs
        exact hs)⟩)
  | succ a ih =>
    rw [dp]
    by_cases h : L (a+1) ≤ t.val ∧ t.val ≤ U (a+1)
    · let _ (s : ↥(Finset.Iic t)) : Finite (GoodPrefix M L U a s.val) := by
        unfold GoodPrefix; infer_instance
      rw [ite_eq_left h,Nat.card_congr (prefixEquiv h),Nat.card_sigma]
      simp_rw [ih]
      exact Finset.sum_attach _ _
    · rw [ite_eq_right h]
      exact Nat.card_eq_zero.mpr (Or.inl ⟨fun g => h (by
        have hs := g.property.2.1 (Fin.last (a+1))
        rw [g.property.2.2] at hs
        exact hs)⟩)

end DynamicProgram

section FinalCount
open scoped BigOperators

def lowerAt (c : Fin n) (i : ℕ) : ℕ := if h : i < n+1 then Lower c ⟨i,h⟩ else 0
def upperAt (c : Fin n) (i : ℕ) : ℕ := if h : i < n+1 then Upper c ⟨i,h⟩ else 0

def GoodAll (M : ℕ) (L U : ℕ → ℕ) (a : ℕ) :=
  {g : Fin (a+1) → Fin (M+1) // Monotone g ∧
    ∀ i, L i.val ≤ (g i).val ∧ (g i).val ≤ U i.val}

def splitLast (M : ℕ) (L U : ℕ → ℕ) (a : ℕ) :
    GoodAll M L U a ≃ Σ t : Fin (M+1), GoodPrefix M L U a t where
  toFun g := ⟨g.val (Fin.last a),⟨g.val,g.property.1,g.property.2,rfl⟩⟩
  invFun v := ⟨v.2.val,v.2.property.1,v.2.property.2.1⟩
  left_inv _ := rfl
  right_inv v := by
    obtain ⟨t,g,h1,h2,h3⟩ := v
    dsimp only at h3 ⊢
    subst t
    rfl

theorem gaps_respect_bounds (c d : Fin n) (e : Fin (n+1) ↪o Fin (n*n+1)) :
    e ∈ Fset c d ↔ ∀ i : Fin (n+1), lowerAt c i.val ≤ ((gapEquiv n e).val i).val ∧
      ((gapEquiv n e).val i).val ≤ upperAt d i.val := by
  simp only [Fset,Finset.mem_filter,Finset.mem_univ,true_and,gapEquiv]
  apply forall_congr'
  intro i
  simp [lowerAt,upperAt,i.isLt]

noncomputable def boundedPositionEquiv (c d : Fin n) :
    ↥(Fset c d) ≃ GoodAll (K n) (lowerAt c) (upperAt d) n where
  toFun e :=
    ⟨(gapEquiv n e.val).val,(gapEquiv n e.val).property,
     (gaps_respect_bounds c d e.val).mp e.property⟩
  invFun g :=
    let x := (gapEquiv n).symm ⟨g.val,g.property.1⟩
    ⟨x, (gaps_respect_bounds c d x).mpr (by
      change ∀ i : Fin (n+1), lowerAt c i.val ≤
        (((gapEquiv n) ((gapEquiv n).symm ⟨g.val,g.property.1⟩)).val i).val ∧
        (((gapEquiv n) ((gapEquiv n).symm ⟨g.val,g.property.1⟩)).val i).val ≤ upperAt d i.val
      rw [Equiv.apply_symm_apply]
      exact g.property.2)⟩
  left_inv e := Subtype.ext ((gapEquiv n).symm_apply_apply e.val)
  right_inv g := by
    apply Subtype.ext
    exact congrArg (fun x : {f : Fin (n+1) → Fin (K n+1) // Monotone f} => x.val) ((gapEquiv n).apply_symm_apply ⟨g.val,g.property.1⟩)

def tabulatedCount (c d : Fin n) : ℕ :=
  ∑ t : Fin (K n+1), dp (K n) (lowerAt c) (upperAt d) n t

theorem fset_eq_dp (c d : Fin n) : (Fset c d).card = tabulatedCount c d := by
  let _ (t : Fin (K n+1)) : Finite (GoodPrefix (K n) (lowerAt c) (upperAt d) n t) := by
    unfold GoodPrefix; infer_instance
  rw [← Fintype.card_coe (Fset c d), ← Nat.card_eq_fintype_card,
    Nat.card_congr (boundedPositionEquiv c d), Nat.card_congr (splitLast _ _ _ _), Nat.card_sigma]
  simp_rw [dp_correct,tabulatedCount]

/-- The published diagonal-minus-overlap answer, evaluated by the checked prefix recurrence. -/
theorem count_unique_positions (hn : 0 < n) :
    Fintype.card {e : Fin (n+1) ↪o Fin (n*n+1) // UniqueMonotoneAt e}
    = ∑ c : Fin n, (tabulatedCount c c - if c.val=0 then 0 else tabulatedCount c (prev c)) := by
  rw [exact_count hn]
  simp_rw [fset_eq_dp]

#print axioms count_unique_positions
end FinalCount

end KiwiLean.Wave45_3
