import KiwiLean.R033.PfaffianPairs

/-! The principal-minor expansion for the Pfaffian of a sum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset
variable {ι : Type*} [LinearOrder ι]
def pfShuffle (p q : Finset ι → ℝ) :=
  pfPairs (fun U V => pfCross U V * (p U * q V))

namespace PfaffianWitness
variable {C D : Matrix ι ι ℝ} {p q : Finset ι → ℝ}

theorem shuffle_left (w : PfaffianWitness C p) (q : Finset ι → ℝ)
    {k : ι} {S : Finset ι} (h : ∀ j ∈ S, k < j) :
    pfPairs (fun U V => pfCross (insert k U) V * (p (insert k U) * q V)) S =
      pfContract (C k) (pfShuffle p q) S := by
  let F := fun j U V => C k j * (spinParity S j * (pfCross U V * (p U * q V)))
  have e : pfContract (C k) (pfShuffle p q) S =
      ∑ j ∈ S, pfPairs (F j) (S.erase j) := by
    simp only [pfContract,pfShuffle,pfPairs,F,Finset.mul_sum]
  rw [e,←pfPairs_sum_left]
  refine pfPairs_congr fun U V he hd => ?_
  have hu : ∀ j ∈ U, k < j := fun j hj => h j (he ▸ mem_union_left V hj)
  have hv : ∀ j ∈ V, k < j := fun j hj => h j (he ▸ mem_union_right U hj)
  have kn : k ∉ U := fun a => (hu k a).false
  rw [pfCross_left V kn,spinParity_first hv,one_mul,w.first hu,pfContract,
    Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have es : spinParity S j = spinParity U j * spinParity V j := by
    rw [←he,spinParity,prod_union hd]
    rfl
  unfold F
  rw [pfCross_erase_left V hj,es]
  ring

theorem shuffle_right (p : Finset ι → ℝ) (w : PfaffianWitness D q)
    {k : ι} {S : Finset ι} (h : ∀ j ∈ S, k < j) :
    pfPairs (fun U V => pfCross U (insert k V) * (p U * q (insert k V))) S =
      pfContract (D k) (pfShuffle p q) S := by
  let F := fun j U V => D k j * (spinParity S j * (pfCross U V * (p U * q V)))
  have e : pfContract (D k) (pfShuffle p q) S =
      ∑ j ∈ S, pfPairs (F j) (S.erase j) := by
    simp only [pfContract,pfShuffle,pfPairs,F,Finset.mul_sum]
  rw [e,←pfPairs_sum_right]
  refine pfPairs_congr fun U V he hd => ?_
  have hu : ∀ j ∈ U, k < j := fun j hj => h j (he ▸ mem_union_left V hj)
  have hv : ∀ j ∈ V, k < j := fun j hj => h j (he ▸ mem_union_right U hj)
  have kn : k ∉ V := fun a => (hv k a).false
  rw [w.first hv,pfContract,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have es : spinParity S j = spinParity U j * spinParity V j := by
    rw [←he,spinParity,prod_union hd]
    rfl
  unfold F
  rw [pfCross_erase_right U hu kn hj (disjoint_left.mp hd.symm hj),es]
  ring

theorem add (w : PfaffianWitness C p) (v : PfaffianWitness D q) :
    PfaffianWitness (C + D) (pfShuffle p q) where
  skew := fun i j => by
    rw [Matrix.add_apply,Matrix.add_apply,w.skew i j,v.skew i j,neg_add]
  empty := by simp [pfShuffle,pfPairs,pfCross,w.empty,v.empty]
  first := by
    intro k S h
    have kn : k ∉ S := fun a => (h k a).false
    rw [pfShuffle,pfPairs_insert _ kn,w.shuffle_left q h,v.shuffle_right p h]
    simp only [pfContract,pfShuffle,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

end PfaffianWitness
#print axioms PfaffianWitness.add
end KiwiLean.R033
