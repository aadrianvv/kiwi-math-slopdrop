module

public import KiwiLean.Wave39_8

/-! Integer supporting lines for the balanced pair lower bound. -/

public section
namespace KiwiLean.Wave39_8

/-- Any integer supporting line gives a lower bound for the balanced pair
count. Apply the pointwise inequality to the two loads in the balanced split. -/
theorem balancedTwo_support {t e : ℕ} (ht : 0 < t) (q : ℤ) :
    2*q*(e : ℤ) - (t : ℤ)*q*(q+1) ≤ balancedTwo t e := by
  let k : ℤ := (e / t : ℕ)
  let r : ℤ := (e % t : ℕ)
  have hr : 0 ≤ r := Int.natCast_nonneg _
  have hrt : r < (t : ℤ) := by
    dsimp [r]
    exact_mod_cast Nat.mod_lt e ht
  have he : (e : ℤ) = (t : ℤ)*k+r := by
    have h := (Nat.mod_add_div e t).symm
    dsimp [k,r]
    exact_mod_cast (h.trans (Nat.add_comm _ _))
  calc
    _ = ((t : ℤ)-r)*(2*q*k-q*(q+1)) + r*(2*q*(k+1)-q*(q+1)) := by
      rw [he]
      ring
    _ ≤ ((t : ℤ)-r)*(k*(k-1)) + r*((k+1)*k) :=
      add_le_add (mul_le_mul_of_nonneg_left (integral_pair_support k q) (sub_nonneg.mpr hrt.le))
        (mul_le_mul_of_nonneg_left (by simpa only [add_sub_cancel_right] using integral_pair_support (k+1) q) hr)
    _ = balancedTwo t e := by
      rw [balancedTwo_replay]
      change _ = (t : ℤ)*k*(k-1)+2*r*k
      ring

#print axioms balancedTwo_support

end KiwiLean.Wave39_8
