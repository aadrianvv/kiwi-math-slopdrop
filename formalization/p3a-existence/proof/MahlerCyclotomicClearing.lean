import EulerPacketCyclotomicSplit

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

theorem cyclotomic_clearing_at_non_coprime_order (β n : ℕ) (hβ : 0<β) (hn : 0<n)
    (h : ¬n.Coprime β) :
    ∃ V R : ℤ[X], V.coeff 0=1 ∧ V.comp (X^β)=V*R ∧ normalizedCyclotomic n∣R := by
  classical
  let d := n.gcd β
  let m := n/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ hn
  have hd1 : 1<d := by
    have H : d≠1 := h
    omega
  have hm : 0<m := Nat.div_pos (Nat.gcd_le_left _ hn) hd
  have he : d*m=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n β)
  have hmn : m<n := by
    rw [←he]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hd1 hm
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_right n β
  have hndvd : n∣β*m := ⟨a,by
    calc β*m = d*a*m := by rw [ha]
         _ = (d*m)*a := by ring
         _ = n*a := by rw [he]⟩
  let D := (β*m).divisors \ m.divisors
  let R : ℤ[X] := ∏ t∈D, cyclotomic t ℤ
  let V : ℤ[X] := 1-X^m
  have hD : n∈D := Finset.mem_sdiff.mpr
    ⟨Nat.mem_divisors.mpr ⟨hndvd,(Nat.mul_pos hβ hm).ne'⟩,
      fun h => (not_le_of_gt hmn) (Nat.divisor_le h)⟩
  refine ⟨V,R,one_sub_pow_coeff0 m hm,?_,?_⟩
  · have H := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (show m∣β*m from dvd_mul_left _ _) (Nat.mul_pos hβ hm).ne'
    have hc : V.comp (X^β) = 1-X^(β*m) := by
      simp [V,sub_comp,pow_comp,pow_mul]
    rw [hc,show V= -(X^m-1) from by dsimp [V];ring,neg_mul]
    change 1-X^(β*m) = -((X^m-1) * (∏ t∈(β*m).divisors \ m.divisors, cyclotomic t ℤ))
    rw [H]
    ring
  · have hn1 : n≠1 := by intro he; exact h (by rw [he]; exact Nat.coprime_one_left _)
    rw [normalizedCyclotomic,ite_eq_right hn1]
    exact Finset.dvd_prod_of_mem _ hD

/-- A polynomial denominator supported at non-coprime orders can be
absorbed by a finite polynomial change of the unknown series. -/
theorem clear_cyclotomic_mahler_denominator (β : ℕ) (hβ : 0<β)
    (D : Finset ℕ) (g : ℕ→ℕ)
    (hD : ∀ n∈D,0<n) (hg : ∀ n∈D,n.Coprime β → g n=0) :
    ∃ V J : ℤ[X], V.coeff 0=1 ∧
      V.comp (X^β) = V * ((∏ n∈D, (normalizedCyclotomic n)^(g n)) * J) := by
  classical
  let Q : ℤ[X] := ∏ n∈D,(normalizedCyclotomic n)^(g n)
  have H (n : ℕ) (hn : n∈D) : ∃ V R : ℤ[X], V.coeff 0=1 ∧
      V.comp (X^β)=V*R ∧ (normalizedCyclotomic n)^(g n)∣R := by
    by_cases h : n.Coprime β
    · exact ⟨1,1,by simp,by simp,by simp [hg n hn h]⟩
    · obtain ⟨V,R,hV,hVR,hdiv⟩ := cyclotomic_clearing_at_non_coprime_order β n hβ (hD n hn) h
      refine ⟨V^g n,R^g n,?_,?_,pow_dvd_pow_of_dvd hdiv _⟩
      · change Polynomial.constantCoeff (V ^ g n)=1
        rw [map_pow,show Polynomial.constantCoeff V=1 from hV,one_pow]
      · rw [pow_comp,hVR,mul_pow]
  let V (n : ℕ) := if hn : n∈D then Classical.choose (H n hn) else 1
  let R (n : ℕ) := if hn : n∈D then Classical.choose (Classical.choose_spec (H n hn)) else 1
  have HV (n : ℕ) (hn : n∈D) : (V n).coeff 0=1 ∧
      (V n).comp (X^β)=V n*R n ∧ (normalizedCyclotomic n)^(g n)∣R n := by
    simp only [V,R,dite_eq_left hn]
    exact Classical.choose_spec (Classical.choose_spec (H n hn))
  have hdvd : Q∣∏ n∈D,R n := Finset.prod_dvd_prod_of_dvd _ _ (fun n hn => (HV n hn).2.2)
  obtain ⟨J,hJ⟩ := hdvd
  refine ⟨∏ n∈D,V n,J,?_,?_⟩
  · change Polynomial.constantCoeff (∏ n∈D,V n) = 1
    rw [map_prod,Finset.prod_eq_one]
    exact fun n hn => (HV n hn).1
  · change Polynomial.compRingHom (X^β) (∏ n∈D,V n)=(∏ n∈D,V n)*(Q*J)
    rw [map_prod,←hJ,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n hn => (HV n hn).2.1

#print axioms clear_cyclotomic_mahler_denominator
end KiwiLean.P3a
