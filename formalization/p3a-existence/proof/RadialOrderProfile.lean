import ExactAngularProfile
import EulerRootMultiplicity
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

noncomputable def extendTorsionProfile (g : TorsionAngle→ℝ) (z : ℂ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, 0<n ∧ z^n=1 then g ⟨z,h⟩ else 0

@[simp] theorem extendTorsionProfile_val (g : TorsionAngle→ℝ) (ζ : TorsionAngle) :
    extendTorsionProfile g ζ.val = g ζ := by
  classical
  rw [extendTorsionProfile,dite_eq_left ζ.2]

theorem primitiveAverage_const_on (n : ℕ) (hn : 0<n) (g : ℂ→ℝ) (a : ℝ)
    (h : ∀ z ∈ primitiveRoots n ℂ, g z=a) : primitiveAverage n g=a := by
  classical
  have hc : 0<(primitiveRoots n ℂ).card := Finset.card_pos.mpr
    ⟨_,(mem_primitiveRoots hn).mpr (Complex.isPrimitiveRoot_exp n hn.ne')⟩
  have ha : (∑ z ∈ primitiveRoots n ℂ, g z) = ∑ _z ∈ primitiveRoots n ℂ, a :=
    Finset.sum_congr rfl h
  rw [primitiveAverage,ha,Finset.sum_const,nsmul_eq_mul,mul_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast hc.ne' : ((primitiveRoots n ℂ).card:ℝ) ≠ 0)]

theorem primitiveAverage_sum {ι : Type*} [Fintype ι] (n : ℕ) (f : ι→ℂ→ℝ) :
    primitiveAverage n (fun z => ∑ i, f i z) = ∑ i, primitiveAverage n (f i) := by
  classical
  unfold primitiveAverage
  rw [← Finset.sum_div,Finset.sum_comm]

theorem primitiveAverage_bound (n : ℕ) (hn : 0<n) (f : ℂ→ℝ) (M l : ℝ)
    (h : ∀ z ∈ primitiveRoots n ℂ, |f z|≤M ∧ l≤f z) :
    |primitiveAverage n f|≤M ∧ l≤primitiveAverage n f := by
  classical
  have hc : 0<(primitiveRoots n ℂ).card := Finset.card_pos.mpr
    ⟨_,(mem_primitiveRoots hn).mpr (Complex.isPrimitiveRoot_exp n hn.ne')⟩
  have hd : 0<((primitiveRoots n ℂ).card:ℝ) := by exact_mod_cast hc
  constructor
  · rw [primitiveAverage, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm M, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz => (h z hz).1
  · rw [primitiveAverage, le_div_iff₀ hd, mul_comm l, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz => (h z hz).2

/-- Average the exact angular equations into a recurrence on positive
integer orders, with the Euler tail on the right. -/
theorem exists_radial_order_profile {ι : Type*} [Fintype ι]
    (w : ι→ℕ) (R : ℤ[X]) (hR0 : R.coeff 0=1)
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E, 0<a.1)
    (hP : (E.map eulerBinomial).prod = algebraMap ℤ[X] (RatFunc ℤ) R /
      algebraMap ℤ[X] (RatFunc ℤ) (1-X))
    (g : TorsionAngle→ℝ) (M l : ℝ) (hg : ∀ ζ, ‖g ζ‖≤M ∧ l≤g ζ)
    (hga : g torsionAngleOne=l)
    (hge : ∀ ζ, (∑ i,g (torsionAnglePow ζ (w i))) =
      ((R.map (algebraMap ℤ ℂ)).rootMultiplicity ζ.val:ℝ) -
        (if ζ.val=1 then 1 else 0)) :
    ∃ f : ℕ→ℝ, f 1=l ∧ (∀ n>0, |f n|≤M ∧ l≤f n) ∧
      ∀ n>0, (∑ i, f (n/n.gcd (w i))) =
        ((E.map (fun a => if n∣a.1 then a.2 else 0)).sum : ℝ) := by
  classical
  let G := extendTorsionProfile g
  let f (n : ℕ) := primitiveAverage n G
  have memAngle (n : ℕ) (hn : 0<n) {z : ℂ} (hz : z∈primitiveRoots n ℂ) :
      ∃ k : ℕ, 0<k ∧ z^k=1 :=
    ⟨n,hn,((mem_primitiveRoots hn).mp hz).pow_eq_one⟩
  refine ⟨f,?_,?_,?_⟩
  · apply primitiveAverage_const_on 1 Nat.one_pos
    intro z hz
    have H := ((mem_primitiveRoots Nat.one_pos).mp hz).pow_eq_one
    rw [pow_one] at H
    simpa only [H, show G 1 = g torsionAngleOne from extendTorsionProfile_val g torsionAngleOne] using hga
  · intro n hn
    apply primitiveAverage_bound n hn
    intro z hz
    let ζ : TorsionAngle := ⟨z,memAngle n hn hz⟩
    rw [show G z = g ζ from extendTorsionProfile_val g ζ, ← Real.norm_eq_abs]
    exact hg ζ
  · intro n hn
    change (∑ i, primitiveAverage (n/n.gcd (w i)) G) = _
    simp_rw [← primitiveAverage_pow n _ hn G]
    rw [← primitiveAverage_sum]
    apply primitiveAverage_const_on n hn
    intro z hz
    have hp := (mem_primitiveRoots hn).mp hz
    let ζ : TorsionAngle := ⟨z,memAngle n hn hz⟩
    have H (i : ι) : G (z^w i) = g (torsionAnglePow ζ (w i)) :=
      extendTorsionProfile_val g (torsionAnglePow ζ (w i))
    simp_rw [H,hge]
    have K := torsion_quotient_order_euler_tail R hR0 E hE hP hn hp
    have hz1 : z=1 ↔ n=1 := by
      rw [← pow_one z,hp.pow_eq_one_iff_dvd,Nat.dvd_one]
    change ((R.map (algebraMap ℤ ℂ)).rootMultiplicity z:ℝ) -
        (if z=1 then 1 else 0) = _
    have KR := congrArg (Int.castRingHom ℝ) K
    rw [map_sub] at KR
    simp only [map_natCast] at KR
    rw [map_multiset_sum, Multiset.map_map] at KR
    simp only [Function.comp_def, apply_ite, map_zero] at KR
    by_cases h : n=1
    · simp only [ite_eq_left h,map_one] at KR
      rw [ite_eq_left (hz1.mpr h)]
      exact KR
    · simp only [ite_eq_right h] at KR
      rw [ite_eq_right (fun h' => h (hz1.mp h'))]
      exact KR

#print axioms exists_radial_order_profile
end KiwiLean.P3a
