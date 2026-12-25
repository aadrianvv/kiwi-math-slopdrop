import KiwiLean.R033.PrefixDyadSum
noncomputable section
namespace KiwiLean.R033
open Finset
def prefixCover (H:ℕ):ℕ:=Nat.find (show ∃i,H≤firstDyadSite i from ⟨H,firstDyad_above H⟩)
theorem prefixCover_large (H:ℕ):H≤firstDyadSite (prefixCover H):=by unfold prefixCover;exact Nat.find_spec (p:=fun j=>H≤firstDyadSite j) _
theorem prefixCover_min {H i:ℕ}(hi:i<prefixCover H):firstDyadSite i<H:=by
  unfold prefixCover at hi
  exact Nat.lt_of_not_ge (Nat.find_min (p:=fun j=>H≤firstDyadSite j) _ hi)
theorem dyad_start_offset (i:ℕ):firstDyadSite i+2=2*(2:ℕ)^i:=by
  unfold firstDyadSite
  have h:(0:ℕ)<2^i:=by positivity
  omega
def actualStart (i:ℕ):ℝ:=2*(2:ℝ)^i
theorem actualStart_pos (i:ℕ):0<actualStart i:=by unfold actualStart;positivity
theorem actualStart_eq (i:ℕ):actualStart i=(firstDyadSite i:ℝ)+2:=by
  unfold actualStart
  exact_mod_cast (dyad_start_offset i).symm
theorem actualStart_cover_lt {i H:ℕ}(hi:i<prefixCover H):actualStart i<(H:ℝ)+2:=by
  rw [actualStart_eq];exact add_lt_add_left (by exact_mod_cast prefixCover_min hi) 2
theorem prefixCover_size (H:ℕ): (2:ℝ)^(prefixCover H)≤(H:ℝ)+2:=by
  cases h:prefixCover H with
  | zero=>simp;linarith only [Nat.cast_nonneg (α:=ℝ) H]
  | succ k=>
    have h':k<prefixCover H:=by omega
    have le:=actualStart_cover_lt h'
    exact le_of_lt (by simpa only [actualStart,pow_succ,mul_comm (2:ℝ)] using le)
#print axioms prefixCover_size
end KiwiLean.R033
