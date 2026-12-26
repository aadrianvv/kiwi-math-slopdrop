import KiwiLean.R033.PfaffianWitness

/-! A two-column determinant calculation for cofactor identities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Matrix

theorem pfBlocks {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M Q : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) (x : ℝ)
    (eq : M * Q = x • (1 : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ)) :
    M.det * Q.toBlocks₁₁.det = x^2 * M.toBlocks₂₂.det := by
  let R := Matrix.fromBlocks Q.toBlocks₁₁ 0 Q.toBlocks₂₁ (1 : Matrix κ κ ℝ)
  let D := Matrix.fromBlocks (x • (1 : Matrix (Fin 2) (Fin 2) ℝ)) M.toBlocks₁₂ 0 M.toBlocks₂₂
  have l (k) (j : Fin 2) : R k (.inl j) = Q k (.inl j) := by cases k <;> rfl
  have r (k) (j : κ) : R k (.inr j) = (1 : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) k (.inr j) := by
    cases k <;> simp [R,one_apply]
  have dl (k) (j : Fin 2) : D k (.inl j) = (x • (1 : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ)) k (.inl j) := by
    cases k <;> simp [D,one_apply]
  have dr (k) (j : κ) : D k (.inr j) = M k (.inr j) := by cases k <;> rfl
  have md : M * R = D := by
    ext k j
    cases j with
    | inl j =>
      rw [dl,←eq,mul_apply,mul_apply]
      simp_rw [l]
    | inr j =>
      rw [dr,mul_apply]
      simp_rw [r,←mul_apply,Matrix.mul_one]
  have e := congrArg Matrix.det md
  unfold D R at e
  rw [det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,
    det_smul,Fintype.card_fin,det_one,det_one,mul_one,mul_one] at e
  exact e

variable {ι : Type*} [LinearOrder ι]
def pfSplit {S : Finset ι} (i j : S) :
    Fin 2 ⊕ ↥((S.erase i.val).erase j.val) → S :=
  Sum.elim (fun a => if a = 0 then i else j) (fun a =>
    ⟨a.val,mem_of_mem_erase (mem_of_mem_erase a.property)⟩)

theorem pfSplit_bijective {S : Finset ι} (i j : S) (ne : i ≠ j) :
    Function.Bijective (pfSplit i j) := by
  constructor
  · have ni (a : ↥((S.erase i.val).erase j.val)) : a.val ≠ i.val :=
      (mem_erase.mp (mem_of_mem_erase a.property)).1
    have nj (a : ↥((S.erase i.val).erase j.val)) : a.val ≠ j.val :=
      (mem_erase.mp a.property).1
    rintro (a|a) (b|b) h
    · fin_cases a <;> fin_cases b <;> simp_all [pfSplit,Ne.symm ne]
    · exfalso
      fin_cases a
      · exact ni b (congrArg Subtype.val h.symm)
      · exact nj b (congrArg Subtype.val h.symm)
    · exfalso
      fin_cases b
      · exact ni a (congrArg Subtype.val h)
      · exact nj a (congrArg Subtype.val h)
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : S => x.val) h))
  · intro a
    by_cases h : a = i
    · exact ⟨.inl 0,h.symm⟩
    by_cases g : a = j
    · exact ⟨.inl 1,g.symm⟩
    exact ⟨.inr ⟨a.val,mem_erase.mpr ⟨fun e => g (Subtype.ext e),
      mem_erase.mpr ⟨fun e => h (Subtype.ext e),a.property⟩⟩⟩,rfl⟩
end KiwiLean.R033
