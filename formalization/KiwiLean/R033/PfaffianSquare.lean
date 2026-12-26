import KiwiLean.R033.PfaffianCofactor
import KiwiLean.R033.PfaffianBlocks

/-! Squaring a first-row Pfaffian gives the determinant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Matrix

variable {ι : Type*} [LinearOrder ι]
def pfAll [Fintype ι] : ↥(univ : Finset ι) ≃ ι :=
  ⟨Subtype.val,fun i => ⟨i,mem_univ i⟩,fun _ => rfl,fun _ => rfl⟩

namespace PfaffianWitness
variable {C : Matrix ι ι ℝ} {p : Finset ι → ℝ} (w : PfaffianWitness C p)
include w

theorem twoColumn (S : Finset ι) {i j : S} (ne : i ≠ j) :
    (pfMinor C S).det * pfCofactor p S i j ^ 2 =
      p S ^ 2 * (pfMinor C ((S.erase i.val).erase j.val)).det := by
  let e := Equiv.ofBijective (pfSplit i j) (pfSplit_bijective i j ne)
  let M := (pfMinor C S).submatrix e e
  let Q := (pfCofactor p S).submatrix e e
  have eq : M * Q = p S • (1 : Matrix _ _ ℝ) := by
    unfold M Q
    rw [submatrix_mul_equiv,w.mulCofactor]
    ext a b
    simp [submatrix_apply,one_apply]
  have dq : Q.toBlocks₁₁.det = pfCofactor p S i j ^ 2 := by
    rw [det_fin_two]
    change pfCofactor p S i i * pfCofactor p S j j -
      pfCofactor p S i j * pfCofactor p S j i = _
    rw [pfCofactor_diag,pfCofactor_diag,pfCofactor_skew p S j i]
    ring
  have d := pfBlocks M Q (p S) eq
  rw [dq,show M.det = (pfMinor C S).det from det_submatrix_equiv_self e _] at d
  exact d

theorem minor_square (S : Finset ι) : (pfMinor C S).det = p S ^ 2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases sn : S.Nonempty
    · by_cases z : p S = 0
      · rw [w.singular S z,z]
        norm_num
      have nz : ∃ i j : S, pfCofactor p S i j ≠ 0 := by
        by_contra! h
        have e : pfCofactor p S = 0 := Matrix.ext fun i j => h i j
        have m := w.mulCofactor S
        rw [e,Matrix.mul_zero] at m
        obtain ⟨i,im⟩ := sn
        have d := congrArg (fun A : Matrix S S ℝ => A ⟨i,im⟩ ⟨i,im⟩) m
        exact z (by simpa using d.symm)
      obtain ⟨i,j,n⟩ := nz
      have ne : i ≠ j := by rintro rfl; exact n (pfCofactor_diag _ _ _)
      have sub : (S.erase i.val).erase j.val ⊂ S :=
        (erase_subset _ _).trans_ssubset (erase_ssubset i.property)
      apply mul_right_cancel₀ (pow_ne_zero 2 n)
      rw [w.twoColumn S ne,ih _ sub,pfCofactor_sq _ _ ne]
    · rw [not_nonempty_iff_eq_empty.mp sn,w.empty,det_isEmpty,one_pow]

theorem square [Fintype ι] : C.det = p univ ^ 2 := by
  rw [←w.minor_square,←det_submatrix_equiv_self pfAll C]
  rfl

end PfaffianWitness
#print axioms PfaffianWitness.square
end KiwiLean.R033
