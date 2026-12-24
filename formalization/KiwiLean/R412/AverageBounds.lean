import KiwiLean.R412.AverageGrowth

/-!
# R412: the scale and radius of the unweighted star recursion

For radius R use k*d layers where d is R divided by 8*k² rounded
down. Each child radius is at most 3R/4. Over h remaining levels allow
a multiplicative radius increase of (k+h)/k rather than repeatedly
rounding a real radius. A cut with d times its boundary no larger
than its volume then costs at most 64*k² per incidence.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Stretch.Cone

def block (k : ℕ) := 8*k*k
def fee (k : ℕ) := 64*k*k
def charge (k h : ℕ) := (h+1)*fee k

variable {k h R s i t d b v : ℕ}

structure Scale (k R d : ℕ) : Prop where
  pos : 0 < k
  steps : 0 < d
  width : block k * d ≤ R
  cost : 4*R ≤ fee k * d

lemma scale (hk : 0 < k) (hr : block k ≤ R) : Scale k R (R / block k) := by
  have hb : 0 < block k := by unfold block; positivity
  have hd := (Nat.le_div_iff_mul_le hb).mpr (show 1 * block k ≤ R by simpa using hr)
  refine ⟨hk,hd,Nat.mul_div_le _ _,?_⟩
  have ht := Nat.lt_mul_div_succ R hb
  have he := Nat.mul_le_mul_left (block k) (show R/block k + 1 ≤ 2*(R/block k) by omega)
  rw [← Nat.mul_assoc,mul_comm (block k) 2,Nat.mul_assoc] at he
  rw [show fee k = 8*block k by unfold fee block; ring,Nat.mul_assoc]
  omega

lemma fee_le_charge (k h : ℕ) : fee k ≤ charge k h :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

lemma next_charge (k h : ℕ) : charge k (h+1) = charge k h + fee k := by
  unfold charge
  ring

lemma Scale.pay (A : Scale k R d) (hb : d*b ≤ v) : 4*R*b ≤ fee k * v := by
  calc
    _ ≤ fee k * d * b := Nat.mul_le_mul_right b A.cost
    _ = fee k * (d*b) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hb

lemma Scale.short (A : Scale k R d) (hi : i < k*d) : 8*k*i ≤ R := by
  calc
    _ ≤ 8*k*(k*d) := Nat.mul_le_mul_left _ hi.le
    _ = block k * d := (Nat.mul_assoc ..).symm
    _ ≤ _ := A.width

lemma Scale.thin (A : Scale k R d) (hi : i < k*d) : 8*i ≤ R := by
  have := Nat.mul_le_mul_right i (Nat.le_mul_of_pos_right 8 A.pos)
  exact this.trans (A.short hi)

lemma Scale.core_small (A : Scale k R d) (hi : i < k*d) : 4*(R/2+2*i) ≤ 3*R := by
  have := A.thin hi
  omega

lemma Scale.child_small (A : Scale k R d) (hi : i < k*d) (ht : R/2 ≤ t)
    (hs : t+1+s = R+2*i) : 4*s ≤ 3*R := by
  have := A.thin hi
  omega

lemma Scale.join_radius (A : Scale k R d) (hh : h+1 ≤ k) (hi : i < k*d)
    (hs : t+1+s = R+2*i) : (k+h)*s+k+(k+h)*t ≤ (k+(h+1))*R := by
  have hx : (k+h)*(2*i) ≤ R := by
    calc
      _ ≤ (4*k)*(2*i) := Nat.mul_le_mul_right _ (by omega)
      _ = 8*k*i := by ring
      _ ≤ R := A.short hi
  calc
    _ ≤ (k+h)*(t+1+s) := by
      rw [mul_add,mul_add,mul_one]
      omega
    _ = (k+h)*R+(k+h)*(2*i) := by rw [hs,mul_add]
    _ ≤ (k+h)*R+R := Nat.add_le_add_left hx _
    _ = _ := by ring

lemma child_depth (hr : 3^(h+1)*R ≤ 4^(h+1)) (hs : 4*s ≤ 3*R) : 3^h*s ≤ 4^h := by
  rw [pow_succ,pow_succ] at hr
  apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
  calc
    _ = 3^h*(4*s) := by ring
    _ ≤ 3^h*(3*R) := Nat.mul_le_mul_left _ hs
    _ = 3^h*3*R := (Nat.mul_assoc ..).symm
    _ ≤ _ := hr.trans_eq (mul_comm _ _)

#print axioms scale
#print axioms Scale.join_radius
#print axioms child_depth
end KiwiLean.R412.Stretch.Cone
