import KiwiLean.R411.PacketNormalization

/-! # Clearing the powers of ten in a stationary window -/
namespace KiwiLean.R411.RationalJets
variable {n k a b : ℕ}

theorem packet_pos (hn : 0 < n) (hk : k ≤ n) : 0 < (packet n 1000 (n-k)).1 := by
  obtain ⟨w,hw,h⟩ := packet_normalization (Nat.sub_le n k)
  have he := (h 1000).1
  rw [show ((1000:ℕ):ℚ)/1000=1 by norm_num,values_one hn hk] at he
  exact_mod_cast (show (0:ℚ) < (packet n 1000 (n-k)).1 from
    he.symm ▸ mul_pos hw (d_pos hn k))

theorem row_cast (hk : k < n) (h : rowOK n k a b) :
    let v := packet n a (n-k)
    let L := ((packet n 1000 (n-k)).1:ℚ)
    let f := (v.2.1:ℚ)
    let u := (v.2.2:ℚ)
    let z := |u*((v.1:ℚ)*u-f*f)|
    let s := (b:ℚ)/10000
    u ≠ 0 ∧ s^k*z*n*(n-1+k) ≤ L*max (u*u) (u*f*n)*(n-1)*(n-k) ∧
      z ≤ s^(n-k)*L*(u*u) := by
  have hn : 0 < n := by omega
  have hd := packet_pos hn hk.le
  let v := packet n a (n-k)
  have hu : 0 ≤ v.2.2*v.2.2 := mul_self_nonneg _
  have hm := hu.trans (le_max_left _ (v.2.2*v.2.1*n))
  obtain ⟨hh,h1,h2⟩ := h
  have h1' := Nat.cast_le (α := ℚ) |>.mpr h1
  have h2' := Nat.cast_le (α := ℚ) |>.mpr h2
  have cast {x : ℤ} (hx : 0 ≤ x) : (x.toNat:ℚ) = (x:ℚ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hx]
  unfold v at hm hu
  push_cast [Nat.cast_sub hk.le,Nat.cast_sub hn,Nat.cast_natAbs,Int.cast_abs,
    cast hd.le,cast hm,cast hu] at h1' h2'
  dsimp only
  refine ⟨by exact_mod_cast hh,?_,?_⟩
  · rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity),mul_comm _ ((10000:ℚ)^k)]
    simpa only [mul_assoc] using h1'
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    mul_comm _ ((10000:ℚ)^(n-k))]
  exact h2'

#print axioms row_cast
end KiwiLean.R411.RationalJets
