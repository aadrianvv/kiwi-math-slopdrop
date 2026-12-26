import KiwiLean.R033.PfaffianBaseline
import KiwiLean.R033.PfaffianSum
import KiwiLean.R033.PfaffianSquare

/-! The sum of the signed principal Pfaffians on an even index set
has square equal to an ordinary determinant. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Matrix
variable {ι : Type*} [LinearOrder ι]
variable {C : Matrix ι ι ℝ} {p : Finset ι → ℝ}

theorem PfaffianWitness.odd_zero (w : PfaffianWitness C p) {S : Finset ι}
    (odd : ¬ Even S.card) : p S = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have sn : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at odd
      simp at odd
    let i := S.min' sn
    have im : i ∈ S := min'_mem S _
    have h : ∀ j ∈ S.erase i, i < j := fun j hj =>
      (S.min'_le j (mem_of_mem_erase hj)).lt_of_ne (mem_erase.mp hj).1.symm
    have e := w.first h
    rw [insert_erase im] at e
    rw [e,pfContract]
    refine sum_eq_zero fun j hj => ?_
    have sub : (S.erase i).erase j ⊂ S :=
      (erase_subset _ _).trans_ssubset (erase_ssubset im)
    have c : S.card = ((S.erase i).erase j).card + 1 + 1 := by
      rw [card_erase_add_one hj, card_erase_add_one im]
    simp only [c,Nat.even_add_one,not_not] at odd
    rw [ih _ sub odd,mul_zero,mul_zero]

variable [Fintype ι]
theorem pfBaseline_all (ev : Even (Fintype.card ι)) : pfBaseline (univ : Finset ι) = 1 := by
  simp [pfBaseline,ev,pfCross,spinParity]

theorem pfBaseline_cofactor (ev : Even (Fintype.card ι)) :
    pfCofactor pfBaseline (univ : Finset ι) =
      -(Matrix.of pfOrder : Matrix ι ι ℝ).submatrix pfAll pfAll := by
  ext i j
  change pfCofactor pfBaseline _ i j = -pfOrder i.val j.val
  by_cases h : i = j
  · subst j
    simp [pfOrder]
  have ne : i.val ≠ j.val := fun e => h (Subtype.ext e)
  let T := ((univ : Finset ι).erase j.val).erase i.val
  have it : i.val ∉ T := notMem_erase _ _
  have jt : j.val ∉ T := fun m => notMem_erase _ _ (mem_of_mem_erase m)
  have e := pfBaseline_insert jt it ne.symm
  have u : insert j.val (insert i.val T) = univ := by
    unfold T
    rw [insert_erase (mem_erase.mpr ⟨ne,i.property⟩),insert_erase j.property]
  rw [u,pfBaseline_all ev] at e
  have s : pfSign j.val i.val = pfOrder i.val j.val := by
    rcases ne.lt_or_gt with l|l <;> simp [pfSign,pfOrder,l,l.not_gt]
  have a : spinParity (univ.erase j.val) i.val = pfOrder i.val j.val * spinParity univ i.val := by
    rw [←s,spinParity_erase_left j.property i.val,←mul_assoc,pfSign_sq,one_mul]
  rw [pfCofactor_entry _ _ h,a]
  change spinParity univ j.val * (pfOrder i.val j.val * spinParity univ i.val * pfBaseline T) = _
  linear_combination pfOrder i.val j.val * e

theorem pfBaseline_mul (ev : Even (Fintype.card ι)) :
    (pfAlternating : Matrix ι ι ℝ) * -(Matrix.of pfOrder) = 1 := by
  have e := pfBaseline_witness.mulCofactor (univ : Finset ι)
  rw [pfBaseline_cofactor ev,pfBaseline_all ev,one_smul] at e
  have d : ((pfAlternating : Matrix ι ι ℝ) * -(Matrix.of pfOrder)).submatrix pfAll pfAll =
      (1 : Matrix ι ι ℝ).submatrix pfAll pfAll := by
    rw [submatrix_one_equiv,←submatrix_mul_equiv _ _ pfAll pfAll pfAll]
    exact e
  ext i j
  exact congrArg (fun A => A (pfAll.symm i) (pfAll.symm j)) d

theorem PfaffianWitness.total (w : PfaffianWitness C p) (ev : Even (Fintype.card ι)) :
    (∑ T ∈ univ.powerset, (-1 : ℝ)^T.card * p T)^2 =
      (1 - Matrix.of pfOrder * C).det := by
  have s : pfShuffle pfBaseline p univ = ∑ T ∈ univ.powerset, (-1 : ℝ)^T.card * p T := by
    unfold pfShuffle
    rw [pfPairs_swap]
    refine sum_congr rfl fun T ht => ?_
    have eq := Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
    by_cases h : Even T.card
    · have hm : Even ((univ : Finset ι) \ T).card := by
        have g : Even (((univ : Finset ι) \ T).card + T.card) := by
          rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ]
          exact ev
        simpa [Nat.even_add,h] using g
      simp only [pfBaseline,hm,ite_true,eq,h.neg_one_pow,←mul_assoc,pfCross_sq]
    · simp [w.odd_zero h]
  have b : (pfAlternating : Matrix ι ι ℝ).det = 1 := by
    rw [pfBaseline_witness.square,pfBaseline_all ev,one_pow]
  have e : (pfAlternating : Matrix ι ι ℝ) * (1 - Matrix.of pfOrder * C) = pfAlternating + C := by
    rw [sub_eq_add_neg,←Matrix.neg_mul,Matrix.mul_add,←Matrix.mul_assoc,pfBaseline_mul ev,
      Matrix.mul_one,Matrix.one_mul]
  rw [←s,←(pfBaseline_witness.add w).square,←e,det_mul,b,one_mul]

#print axioms PfaffianWitness.total
end KiwiLean.R033
