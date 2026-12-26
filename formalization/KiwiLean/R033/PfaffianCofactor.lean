import KiwiLean.R033.PfaffianWitness

/-! A Pfaffian cofactor matrix and the singular case of the square formula. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Matrix

variable {ι : Type*} [LinearOrder ι]
def pfMinor (C : Matrix ι ι ℝ) (S : Finset ι) : Matrix S S ℝ :=
  C.submatrix Subtype.val Subtype.val

def pfColumn (p : Finset ι → ℝ) (T : Finset ι) (i : ι) : ℝ :=
  if i ∈ T then spinParity T i * p (T.erase i) else 0

def pfCofactor (p : Finset ι → ℝ) (S : Finset ι) : Matrix S S ℝ :=
  .of fun i j => spinParity S j.val * pfColumn p (S.erase j.val) i.val

variable {C : Matrix ι ι ℝ} {p : Finset ι → ℝ} {S T : Finset ι}
theorem pfColumn_sum (sub : T ⊆ S) (i : ι) :
    (∑ j : S, C i j.val * pfColumn p T j.val) = pfContract (C i) p T := by
  rw [←sum_subtype S (fun _ => Iff.rfl) (fun j => C i j * pfColumn p T j)]
  simp only [pfColumn,mul_ite,mul_zero,←Finset.sum_filter]
  rw [show S.filter (· ∈ T) = T by ext j; simp; exact fun h => sub h]
  rfl

@[simp] theorem pfCofactor_diag (p : Finset ι → ℝ) (S : Finset ι) (i : S) :
    pfCofactor p S i i = 0 := by simp [pfCofactor,pfColumn]

theorem pfCofactor_entry (p : Finset ι → ℝ) (S : Finset ι) {i j : S} (ne : i ≠ j) :
    pfCofactor p S i j = spinParity S j.val *
      (spinParity (S.erase j.val) i.val * p ((S.erase j.val).erase i.val)) := by
  simp [pfCofactor,pfColumn,ne]

theorem pfCofactor_skew (p : Finset ι → ℝ) (S : Finset ι) (i j : S) :
    pfCofactor p S i j = -pfCofactor p S j i := by
  by_cases ne : i = j
  · subst i
    simp
  rw [pfCofactor_entry p S ne,pfCofactor_entry p S (Ne.symm ne),←mul_assoc,←mul_assoc,
    spinParity_swap j.property i.property (fun e => ne (Subtype.ext e.symm)),erase_right_comm,
    neg_mul]

theorem pfCofactor_sq (p : Finset ι → ℝ) (S : Finset ι) {i j : S} (ne : i ≠ j) :
    pfCofactor p S i j ^ 2 = p ((S.erase i.val).erase j.val) ^ 2 := by
  rw [pfCofactor_entry p S ne,erase_right_comm,mul_pow,mul_pow,sq (spinParity _ _),
    spinParity_sq,sq (spinParity _ _),spinParity_sq,one_mul,one_mul]

namespace PfaffianWitness
variable (w : PfaffianWitness C p)
include w

theorem mulCofactor (S : Finset ι) :
    pfMinor C S * pfCofactor p S = p S • (1 : Matrix S S ℝ) := by
  ext i j
  rw [mul_apply,Matrix.smul_apply,one_apply,smul_eq_mul]
  change (∑ k : S, C i.val k.val * (spinParity S j.val *
    pfColumn p (S.erase j.val) k.val)) = _
  simp_rw [mul_left_comm (C _ _) (spinParity _ _),←Finset.mul_sum]
  rw [pfColumn_sum (erase_subset _ _)]
  by_cases e : i = j
  · subst j
    rw [←w.row _ _ (notMem_erase _ _),insert_erase i.property,spinParity_erase,
      ←mul_assoc,spinParity_sq,one_mul,ite_eq_left rfl,mul_one]
  rw [w.repeated _ _ (mem_erase.mpr ⟨fun h => e (Subtype.ext h),i.property⟩),
    ite_eq_right e,mul_zero,mul_zero]

theorem singular (S : Finset ι) (z : p S = 0) : (pfMinor C S).det = 0 := by
  let A := S.powerset.filter fun T => p T ≠ 0
  have am : ∅ ∈ A := by simp [A,w.empty]
  obtain ⟨T,tm,mx⟩ := Finset.exists_max_image A Finset.card ⟨_,am⟩
  have ts : T ⊆ S := mem_powerset.mp (mem_filter.mp tm).1
  have nt : p T ≠ 0 := (mem_filter.mp tm).2
  obtain ⟨j,jm,jn⟩ := Set.exists_of_ssubset (show (↑T : Set ι) ⊂ ↑S from
    Finset.coe_ssubset.mpr (ts.ssubset_of_ne (by rintro rfl; exact nt z)))
  let U := insert j T
  have us : U ⊆ S := insert_subset jm ts
  let v : S → ℝ := fun k => pfColumn p U k.val
  have nz : v ≠ 0 := by
    intro h
    have e := congrFun h (⟨j,jm⟩ : S)
    simp only [v,pfColumn,U,mem_insert_self,ite_true,erase_insert (show j ∉ T from jn),
      Pi.zero_apply] at e
    exact mul_ne_zero (spinParity_ne _ _) nt e
  have kernel : pfMinor C S *ᵥ v = 0 := by
    ext i
    change (∑ k : S, C i.val k.val * pfColumn p U k.val) = 0
    rw [pfColumn_sum us]
    by_cases im : i.val ∈ U
    · exact w.repeated _ _ im
    rw [←w.row _ _ im]
    have a : p (insert i.val U) = 0 := by
      by_contra hn
      have m := mx _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset i.property us),hn⟩)
      rw [card_insert_of_notMem im,show U = insert j T from rfl,
        card_insert_of_notMem (show j ∉ T from jn)] at m
      omega
    rw [a,mul_zero]
  by_contra h
  have inj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr h))
  exact nz (inj (by rw [kernel,Matrix.mulVec_zero]))

end PfaffianWitness
#print axioms PfaffianWitness.singular
end KiwiLean.R033
