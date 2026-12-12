import P3aIntPolyCode
import P3aMahlerEffectivePrefix
import Mathlib.RingTheory.PowerSeries.Inverse

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

/-- Solve convolution against a unit constant term by triangular recursion. -/
def effectiveDecodeCoeff (g b : ℕ → ℤ) (n : ℕ) : ℤ :=
  b n - ∑ j ∈ Finset.range n,
    (if _hj : j<n then effectiveDecodeCoeff g b j else 0)*g (n-j)
termination_by n

theorem effectiveDecodeCoeff_convolution (g b : ℕ → ℤ) (h0 : g 0=1) (n : ℕ) :
    IntPolyCode.convCoeff (effectiveDecodeCoeff g b) g n = b n := by
  unfold IntPolyCode.convCoeff
  rw [Finset.sum_range_succ,Nat.sub_self,h0,mul_one]
  conv_lhs => arg 2; rw [effectiveDecodeCoeff]
  have H : (∑ j ∈ Finset.range n, effectiveDecodeCoeff g b j * g (n-j)) =
      ∑ j ∈ Finset.range n, (if _hj : j<n then effectiveDecodeCoeff g b j else 0)*g (n-j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [dite_eq_left (Finset.mem_range.mp hj)]
  rw [←H]
  ring

/-- Existence of the normalized Mahler solution, given a polynomial
with constant coefficient one. -/
theorem effectiveMahlerSeries_eq {β : ℕ} (hβ : 1 < β) (K : ℤ[X]) (hK : K.coeff 0=1) :
    let G : ℤ⟦X⟧ := PowerSeries.mk (effectiveMahlerCoeff β K.coeff)
    PowerSeries.constantCoeff G=1 ∧
      G=(K:ℤ⟦X⟧)*PowerSeries.expand β (by omega) G := by
  dsimp only
  constructor
  · rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,effectiveMahlerCoeff]
    rfl
  · ext n
    rw [PowerSeries.coeff_mk]
    by_cases hn : n=0
    · subst n
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,Polynomial.constantCoeff_coe,
        PowerSeries.constantCoeff_expand,hK,one_mul,←PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_mk]
    · rw [effectiveMahlerCoeff,ite_eq_right hn,mul_comm (K:ℤ⟦X⟧),PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hd : i/β < n := (Nat.div_le_div_right hi').trans_lt
        (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hβ)
      simp only [PowerSeries.coeff_expand,Polynomial.coeff_coe]
      by_cases hdiv : β ∣ i <;> simp [hdiv,hd]

/-- Decode a Boolean prefix as the unique bounded-degree multiplier for G. -/
def effectiveStateCode (D β : ℕ) (K : IntPolyCode) (b : Fin (D+1) → Bool) : IntPolyCode :=
  IntPolyCode.pack (D+1) (effectiveDecodeCoeff (effectiveMahlerCoeff β K.coeff)
    (fun n => if h : n < D+1 then if b ⟨n,h⟩ then 1 else 0 else 0))

theorem effectiveStateCode_matches_bits (D β : ℕ) (K : IntPolyCode) (b : Fin (D+1)→Bool)
    {G : ℤ⟦X⟧} (hG0 : PowerSeries.constantCoeff G = 1)
    (hcoeff : ∀ n, PowerSeries.coeff n G = effectiveMahlerCoeff β K.coeff n)
    (n : ℕ) (hn : n≤D) :
    PowerSeries.coeff n (((effectiveStateCode D β K b).poly : ℤ⟦X⟧)*G) =
      if b ⟨n,Nat.lt_succ_of_le hn⟩ then 1 else 0 := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let g := effectiveMahlerCoeff β K.coeff
  let v : ℕ→ℤ := fun n => if h : n < D+1 then if b ⟨n,h⟩ then 1 else 0 else 0
  have H : (∑ i ∈ Finset.range (n+1),
    PowerSeries.coeff i ↑(effectiveStateCode D β K b).poly * PowerSeries.coeff (n-i) G) =
      IntPolyCode.convCoeff (effectiveDecodeCoeff g v) g n := by
    unfold IntPolyCode.convCoeff
    apply Finset.sum_congr rfl
    intro i hi
    have H := Finset.mem_range.mp hi
    rw [Polynomial.coeff_coe,IntPolyCode.coeff_poly,effectiveStateCode,IntPolyCode.coeff_pack,
      ite_eq_left (show i<D+1 by omega),hcoeff]
  rw [H]
  have hg : g 0=1 := by
    change effectiveMahlerCoeff β K.coeff 0 = 1
    rw [←hcoeff,PowerSeries.coeff_zero_eq_constantCoeff,hG0]
  rw [effectiveDecodeCoeff_convolution g v hg]
  simp [v,hn]

#print axioms effectiveMahlerSeries_eq
#print axioms effectiveStateCode_matches_bits
end KiwiLean.P3a
