import KiwiLean.R411.HighIntervals
import KiwiLean.R411.PacketNormalization

/-! # The common scale in the integer recurrence -/
namespace KiwiLean.R411.HighTable
open RationalJets
variable {n m k a b D : ℕ}

theorem packet_normalization (hD : 0 < D) (hm : m ≤ n) :
    ∃ w : ℚ, 0 < w ∧ ∀ a : ℕ,
    let v := packet n a D m
    let z := values n (a/D) m
    (v.1:ℚ) = w*z.1 ∧ (v.2.1:ℚ) = w*z.2.1 ∧ (v.2.2:ℚ) = w*z.2.2 := by
  induction m with
  | zero =>
    refine ⟨(2^(n-1)*(n.factorial:ℚ))⁻¹,by positivity,?_⟩
    intro a
    simp [packet,values]
    field_simp
  | succ m ih =>
    obtain ⟨w,hw,h⟩ := ih (by omega)
    let k := n-(m+1)
    have hkn : k < n := by unfold k; omega
    have hp : (k:ℚ)^2 < (n:ℚ)^2 := by gcongr
    have hd := sub_pos.mpr hp
    refine ⟨(D:ℚ)^2*((n:ℚ)^2-k^2)*w,by positivity,?_⟩
    intro a
    obtain ⟨h1,h2,h3⟩ := h a
    rw [packet,values]
    dsimp only
    rw [show n-(m+1)=k by rfl]
    have hh : k^2 ≤ n^2 := by gcongr
    push_cast [Nat.cast_sub hh]
    rw [h1,h2]
    refine ⟨?_,by ring,by ring⟩
    field_simp

theorem packet_pos (hD : 0 < D) (hn : 0 < n) (hk : k ≤ n) : 0 < (packet n D D (n-k)).1 := by
  obtain ⟨w,hw,h⟩ := packet_normalization hD (Nat.sub_le n k)
  have he := (h D).1
  rw [div_self (by positivity : (D:ℚ) ≠ 0),values_one hn hk] at he
  exact_mod_cast (show (0:ℚ) < (packet n D D (n-k)).1 from
    he.symm ▸ mul_pos hw (d_pos hn k))

def ratio (n k : ℕ) := (score n k:ℚ)/10^9

theorem row_cast (hk : k < n) (hD : 0 < D) (h : comparison n k a b D) :
    let v := packet n a D (n-k)
    let L := ((packet n D D (n-k)).1:ℚ)
    let f := (v.2.1:ℚ)
    let u := (v.2.2:ℚ)
    let z := |u*((v.1:ℚ)*u-f*f)|
    let s := (b:ℚ)/10000
    u ≠ 0 ∧ (D=1000 ∨ 0 ≤ u*f) ∧
    s^k*z ≤ L*(if D=1000 then max (u*u) (u*f*n) else u*u)*ratio n k ∧
      z ≤ s^(n-k)*L*(u*u)*ratio n k := by
  have hn : 0 < n := by omega
  have hd := packet_pos hD hn hk.le
  let v := packet n a D (n-k)
  have hu : 0 ≤ v.2.2*v.2.2 := mul_self_nonneg _
  have hm := hu.trans (le_max_left _ (v.2.2*v.2.1*n))
  obtain ⟨hh,hf,h1,h2⟩ := h
  have h1' := Nat.cast_le (α := ℚ) |>.mpr h1
  have h2' := Nat.cast_le (α := ℚ) |>.mpr h2
  have cast {x : ℤ} (hx : 0 ≤ x) : (x.toNat:ℚ) = (x:ℚ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hx]
  unfold v at hm hu
  dsimp only
  refine ⟨by exact_mod_cast hh,hf.imp_right (fun h => by exact_mod_cast h),?_,?_⟩
  · rw [ratio,div_pow,div_mul_eq_mul_div,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ ((10000:ℚ)^k)]
    split_ifs with he
    · rw [ite_eq_left he] at h1'
      push_cast [Nat.cast_natAbs,Int.cast_abs,cast hd.le,cast hm] at h1'
      simpa only [mul_assoc,show (10:ℚ)^9=1000000000 by norm_num] using h1'
    rw [ite_eq_right he] at h1'
    push_cast [Nat.cast_natAbs,Int.cast_abs,cast hd.le,cast hu] at h1'
    simpa only [mul_assoc,show (10:ℚ)^9=1000000000 by norm_num] using h1'
  push_cast [Nat.cast_natAbs,Int.cast_abs,cast hd.le,cast hu] at h2'
  rw [ratio,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,←mul_div_assoc,
    le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    mul_comm _ ((10000:ℚ)^(n-k))]
  simpa only [mul_assoc,show (10:ℚ)^9=1000000000 by norm_num] using h2'

#print axioms row_cast
end KiwiLean.R411.HighTable
