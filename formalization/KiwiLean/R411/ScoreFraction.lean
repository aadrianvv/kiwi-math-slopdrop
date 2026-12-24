import KiwiLean.R411.SecondCertificate

/-! Nonnegative fractions for kernel evaluation of the two test bounds.
No gcd is needed. Rounding down after a comparison keeps the size of
subsequent integer powers under control. -/
namespace KiwiLean.R411.HighTable
set_option autoImplicit false

structure Fr where
  a : ℕ
  b : ℕ
  pos : 0 < b

namespace Fr

def val (x : Fr) : ℚ := x.a / (x.b : ℚ)
def ofN (n : ℕ) : Fr := ⟨n,1,by decide⟩
instance : NatCast Fr := ⟨ofN⟩
instance (n : ℕ) : OfNat Fr n := ⟨ofN n⟩
instance : Mul Fr := ⟨fun x y => ⟨x.a*y.a,x.b*y.b,Nat.mul_pos x.pos y.pos⟩⟩
instance : Add Fr := ⟨fun x y => ⟨x.a*y.b + y.a*x.b,x.b*y.b,Nat.mul_pos x.pos y.pos⟩⟩
instance : Sub Fr := ⟨fun x y => ⟨x.a*y.b - y.a*x.b,x.b*y.b,Nat.mul_pos x.pos y.pos⟩⟩
instance : Pow Fr ℕ := ⟨fun x n => ⟨x.a^n,x.b^n,pow_pos x.pos _⟩⟩
instance : Div Fr := ⟨fun x y => if h : 0 < y.a then
    ⟨x.a*y.b,x.b*y.a,Nat.mul_pos x.pos h⟩ else 0⟩

def le (x y : Fr) := decide (x.a*y.b ≤ y.a*x.b)
def lt (x y : Fr) := decide (x.a*y.b < y.a*x.b)
def smaller (x y : Fr) : Fr := if x.le y then x else y
def down (x : Fr) : Fr := ⟨x.a * 10000000 / x.b,10000000,by decide⟩

variable (x y : Fr)
theorem pos_cast : 0 < (x.b : ℚ) := by exact_mod_cast x.pos
theorem nonneg : 0 ≤ x.val := div_nonneg (by positivity) x.pos_cast.le

@[simp] theorem nat_val (n : ℕ) : (n : Fr).val = (n : ℚ) := by
  change (n : ℚ) / 1 = _; simp
@[simp] theorem literal (n : ℕ) : (ofNat(n) : Fr).val = (n : ℚ) := by
  change (n : ℚ) / 1 = _; simp
@[simp] theorem mul : (x*y).val = x.val*y.val := by
  change ((↑(x.a*y.a) : ℚ) / ↑(x.b*y.b)) = _
  rw [Nat.cast_mul,Nat.cast_mul,val,val,div_mul_div_comm]
@[simp] theorem pow (n : ℕ) : (x^n).val = x.val^n := by
  change ((↑(x.a^n) : ℚ) / ↑(x.b^n)) = _
  rw [Nat.cast_pow,Nat.cast_pow,val,div_pow]
@[simp] theorem add : (x+y).val = x.val+y.val := by
  change ((↑(x.a*y.b+y.a*x.b) : ℚ) / ↑(x.b*y.b)) = _
  have xp := x.pos_cast
  have yp := y.pos_cast
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,val,val]
  field_simp
@[simp] theorem div : (x/y).val = x.val/y.val := by
  by_cases h : 0 < y.a
  · change (if h : 0 < y.a then Fr.mk _ _ (Nat.mul_pos x.pos h) else 0).val = _
    rw [dite_eq_left h]
    simp only [val,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have z : y.a = 0 := by omega
  change (if h : 0 < y.a then Fr.mk _ _ (Nat.mul_pos x.pos h) else 0).val = _
  rw [dite_eq_right h,literal,val,val,z]
  simp
theorem sub : (x-y).val = max 0 (x.val-y.val) := by
  change ((↑(x.a*y.b-y.a*x.b) : ℚ) / ↑(x.b*y.b)) = _
  have xp := x.pos_cast
  have yp := y.pos_cast
  have eq : x.val-y.val = ((x.a:ℚ)*y.b-y.a*x.b)/((x.b:ℚ)*y.b) := by
    rw [val,val]
    field_simp
  rw [Nat.cast_mul,eq]
  have p := mul_pos x.pos_cast y.pos_cast
  rcases le_total (y.a*x.b) (x.a*y.b) with h|h
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,max_eq_right]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) p.le
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_left]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) p.le

@[simp] theorem le_iff : x.le y = true ↔ x.val ≤ y.val := by
  rw [le,decide_eq_true_eq,val,val,div_le_div_iff₀ x.pos_cast y.pos_cast]
  norm_cast
@[simp] theorem lt_iff : x.lt y = true ↔ x.val < y.val := by
  rw [lt,decide_eq_true_eq,val,val,div_lt_div_iff₀ x.pos_cast y.pos_cast]
  norm_cast
@[simp] theorem smaller_val : (x.smaller y).val = min x.val y.val := by
  unfold smaller
  split
  · exact (min_eq_left ((le_iff ..).mp ‹_›)).symm
  exact (min_eq_right (le_of_not_ge (mt (le_iff ..).mpr ‹_›))).symm
theorem down_le : x.down.val ≤ x.val := by
  rw [val,val,div_le_div_iff₀ x.down.pos_cast x.pos_cast]
  exact_mod_cast (Nat.div_mul_le_self (x.a * 10000000) x.b)
end Fr
end KiwiLean.R411.HighTable
