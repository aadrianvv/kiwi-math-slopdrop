import KiwiLean.FeigenbaumLimit.Wave11FDyadic
import KiwiLean.FeigenbaumLimit.Wave11FInterlace

namespace KiwiLean.Wave11F
open Matrix KiwiLean.Feigenbaum
open scoped Matrix
noncomputable section

def innerVert (n : ℕ) (i : Vert n) : Prop := 0 < i.val ∧ i.val< 2^n
def coreVert (n : ℕ) (i : Vert (n+1)) : Prop :=
  0 < i.val ∧ i.val< 2^(n+1) ∧ i.val ≠ 2^n

instance innerVertDec (n : ℕ) : DecidablePred (innerVert n) := fun i => by unfold innerVert; infer_instance
instance coreVertDec (n : ℕ) : DecidablePred (coreVert n) := fun i => by unfold coreVert; infer_instance

abbrev Interior (n : ℕ) := {i : Vert n // innerVert n i}
abbrev Core (n : ℕ) := {i : Vert (n+1) // coreVert n i}

def interiorMatrix (n : ℕ) : Matrix (Interior n) (Interior n) ℝ :=
  (adjacencyReal n).submatrix Subtype.val Subtype.val
def coreMatrix (n : ℕ) : Matrix (Core n) (Core n) ℝ :=
  (adjacencyReal (n+1)).submatrix Subtype.val Subtype.val

lemma powNext (n : ℕ) : 2^(n+1)=2^n*2 := pow_succ ..

def coreInl (n : ℕ) (j : Interior n) : Core n :=
  ⟨⟨j.val.val,by have h : j.val.val<2^n := j.prop.2; rw [powNext]; omega⟩,
    by
      have h : 0 < j.val.val ∧ j.val.val<2^n := j.prop
      change 0 < j.val.val ∧ j.val.val<2^(n+1) ∧ j.val.val≠2^n
      rw [powNext]
      omega⟩

def coreInr (n : ℕ) (j : Interior n) : Core n :=
  ⟨⟨j.val.val+2^n,by have h : j.val.val<2^n := j.prop.2; rw [powNext]; omega⟩,
    by
      have h : 0 < j.val.val ∧ j.val.val<2^n := j.prop
      change 0 < j.val.val+2^n ∧ j.val.val+2^n<2^(n+1) ∧ j.val.val+2^n≠2^n
      rw [powNext]
      omega⟩

def uncore (n : ℕ) (j : Core n) : Interior n ⊕ Interior n :=
  if hJ : j.val.val<2^n then
    .inl ⟨⟨j.val.val,by omega⟩,by exact ⟨j.prop.1,hJ⟩⟩
  else
    .inr ⟨⟨j.val.val-2^n,by have h := j.prop.2.1; have H := powNext n; omega⟩,
      by
        have h := j.prop
        change 0 < j.val.val ∧ j.val.val<2^(n+1) ∧ j.val.val≠2^n at h
        change 0 < j.val.val-2^n ∧ j.val.val-2^n<2^n
        have H := powNext n
        omega⟩

def coreEquiv (n : ℕ) : Interior n ⊕ Interior n ≃ Core n where
  toFun := Sum.elim (coreInl n) (coreInr n)
  invFun := uncore n
  left_inv := by
    intro a
    rcases a with a|a
    · change uncore n (coreInl n a)=.inl a
      unfold uncore
      split
      · rfl
      · exact False.elim (by rename_i h; exact h a.prop.2)
    · change uncore n (coreInr n a)=.inr a
      unfold uncore
      split
      · exfalso
        rename_i h
        change a.val.val+2^n<2^n at h
        omega
      · exact congrArg Sum.inr (Subtype.ext (Fin.ext (Nat.add_sub_cancel ..)))
  right_inv := by
    intro a
    unfold uncore
    split <;> apply Subtype.ext <;> apply Fin.ext
    · rfl
    · change a.val.val-2^n+2^n=a.val.val
      omega

@[simp] theorem coreEquiv_inl (n : ℕ) (i : Interior n) :
    (coreEquiv n (.inl i)).val.val=i.val.val := rfl
@[simp] theorem coreEquiv_inr (n : ℕ) (i : Interior n) :
    (coreEquiv n (.inr i)).val.val=i.val.val+2^n := rfl

def entry (n i j : ℕ) : ℝ := if Adj n i j then 1 else 0

theorem adjacencyReal_entry (n : ℕ) (i j : Vert n) : adjacencyReal n i j=entry n i.val j.val := by
  by_cases h : Adj n i.val j.val <;> simp [adjacencyReal,adjacency,entry,h]

theorem entry_congr {n m i j u v : ℕ} (h : Adj n i j ↔ Adj m u v) :
    entry n i j=entry m u v := by
  by_cases H : Adj n i j
  · simp [entry,H,h.mp H]
  · have H' : ¬Adj m u v := fun G => H (h.mpr G)
    simp [entry,H,H']

set_option linter.unusedSimpArgs false in
theorem core_eq_blocks (n : ℕ) :
    (coreMatrix n).submatrix (coreEquiv n) (coreEquiv n) =
      fromBlocks (interiorMatrix n) 0 0 (interiorMatrix n) := by
  have H : 2^(n+1)=2^n*2 := pow_succ ..
  have HP : 0 < 2^n := by positivity
  ext i j
  rcases i with i|i <;> rcases j with j|j
  all_goals
    have hi := i.prop
    have hj := j.prop
    change 0 < i.val.val ∧ i.val.val< 2^n at hi
    change 0 < j.val.val ∧ j.val.val< 2^n at hj
    simp only [coreMatrix,interiorMatrix,submatrix_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,adjacencyReal_entry,coreEquiv_inl,coreEquiv_inr]
  · exact entry_congr (adj_before_level n _ _ (by omega) (by omega))
  · exact ite_eq_right (no_cross_mid n i.val.val (j.val.val+2^n) hi.2 (by omega) (by omega))
  · exact ite_eq_right (fun h => (no_cross_mid n j.val.val (i.val.val+2^n) hj.2 (by omega) (by omega)) ((adj_comm ..).mp h))
  · exact entry_congr ((adj_before_level n _ _ (by omega) (by omega)).trans
      (by simpa only [one_mul] using adj_shift n 1 i.val.val j.val.val))

#print axioms core_eq_blocks
end
end KiwiLean.Wave11F
