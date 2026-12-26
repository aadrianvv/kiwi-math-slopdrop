import KiwiLean.S0047.SparseMN

/-! Small-block coefficients of the actual Murnaghan–Nakayama recurrence.
First strip the cycles of a chosen small Young subgroup. No ordering of the
list of cycles is assumed, and the large factor never needs a character table. -/
namespace KiwiLean.S0047.BlockSkew
open Finset

/-- Coefficient after peeling the given small cycles, with a large block of size d. -/
def coeff (d : ℕ) (u : List ℕ) : List ℕ → List ℕ → ℤ
  | [], b => if u=b then 1 else 0
  | _::s, b => ∑ r∈ sparseLower u (s.sum+d), rowRimWeight u r * coeff d r s b

/-- An exact linear expansion against every choice of actual tail cycles. -/
theorem mn_append (u v t : List ℕ)
    (hu : validRows u (v.sum+t.sum) (v.sum+t.sum)) :
    mnRows u (v++t) = ∑ b∈(partitionRows t.sum t.sum).toFinset,
      coeff t.sum u v b * mnRows b t := by
  induction v generalizing u with
  | nil =>
    have hv : u ∈ (partitionRows t.sum t.sum).toFinset := by
      apply List.mem_toFinset.mpr
      exact (mem_partitionRows _ _ _).mpr (by simpa only [List.sum_nil,zero_add] using hu)
    rw [List.nil_append]
    calc
      mnRows u t = coeff t.sum u [] u * mnRows u t := by simp [coeff]
      _ = _ := (Finset.sum_eq_single (f:=fun b : List ℕ => coeff t.sum u [] b * mnRows b t) u
        (fun b _ ne => by simp [coeff, Ne.symm ne])
        (fun absent => False.elim (absent hv))).symm
  | cons k v ih =>
    rw [List.cons_append,mnRows_eq_sparse u k (v++t) (by
      simpa only [List.sum_cons,List.sum_append,add_assoc] using hu)]
    rw [List.sum_append]
    calc
      _ = ∑ r∈sparseLower u (v.sum+t.sum), rowRimWeight u r *
          (∑ b∈(partitionRows t.sum t.sum).toFinset,
             coeff t.sum r v b * mnRows b t) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [ih r (Finset.mem_filter.mp hr).2.1]
      _ = _ := by
        simp only [coeff,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        exact Finset.sum_comm

#print axioms mn_append
end KiwiLean.S0047.BlockSkew
