import DivisorPolynomialProfile
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
/-- A normalized numerator and its analytic product recurrence yield an
integer polynomial with exactly the indicator's multiplicities in the disk.
The same polynomial's algebraic multiplicities obey the nontorsion
recurrence globally, before taking any analytic quotient. -/
theorem exists_Z_disk_divisor
    {J : Type*} [Fintype J] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (w : J → ℕ) (hw : ∀ i, k < w i)
    (F : ℂ → ℂ) (Q : ℤ[X]) (hQ : Q.coeff 0 = 1)
    (hF0 : F 0 = 1) (han : ∀ z, ‖z‖ < 1 → AnalyticAt ℂ F z)
    (hfinite : ∀ z, ‖z‖ < 1 → analyticOrderAt F z ≠ ⊤)
    (hrec : ∀ y, ‖y‖ < 1 → y ≠ 0 →
      ((Q.map (algebraMap ℤ ℂ)).rootMultiplicity y : ℕ∞) =
        (∑ _ : Fin m, analyticOrderAt F (y ^ k)) + ∑ i, analyticOrderAt F (y ^ w i)) :
    ∃ U : ℤ[X], U.coeff 0 = 1 ∧
      (∀ z, ‖z‖ < 1 → (U.map (algebraMap ℤ ℂ)).rootMultiplicity z =
        (analyticOrderAt F z).toNat) ∧
      (∀ z, ¬IsNontorsionPoint z → (U.map (algebraMap ℤ ℂ)).rootMultiplicity z = 0) ∧
      (∀ y : ℂ, IsNontorsionPoint y →
        m * (U.map (algebraMap ℤ ℂ)).rootMultiplicity (y^k) +
          ∑ i, (U.map (algebraMap ℤ ℂ)).rootMultiplicity (y^w i) =
        (Q.map (algebraMap ℤ ℂ)).rootMultiplicity y) := by
  let K := AlgebraicClosure ℚ
  let e : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  let P := Q.map (algebraMap ℤ K)
  have hn : Q ≠ 0 := by intro h; rw [h, coeff_zero] at hQ; omega
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ K) Int.cast_injective).mpr hn
  have hmap (V : ℤ[X]) : (V.map (algebraMap ℤ K)).map e = V.map (algebraMap ℤ ℂ) := by
    rw [Polynomial.map_map]
    congr
    exact Subsingleton.elim _ _
  obtain ⟨μ,hS,hint,hfix,hrel,hanal⟩ :=
    exists_integral_invariant_nontorsion_divisor (K:=K) hk hm w hw F Q hQ hfinite hrec
  obtain ⟨U,hU0,hU⟩ := exists_Z_divisor_polynomial μ hS (fun a ha => (hint a ha).2)
    (fun a σ => hfix a σ.toRingEquiv)
  have hu : U ≠ 0 := by intro h; rw [h,coeff_zero] at hU0; omega
  have hμ0 : μ 0 = 0 := by
    by_contra ht
    exact (hint 0 ht).1.1 rfl
  have hup (a : K) : (U.map (algebraMap ℤ K)).rootMultiplicity a = μ a := by
    exact (congrArg (fun V : K[X] => V.rootMultiplicity a) hU).trans
      (divisor_polynomial_profile μ hS hμ0 a)
  have htransfer (V : ℤ[X]) (a : K) : (V.map (algebraMap ℤ ℂ)).rootMultiplicity (e a) =
      (V.map (algebraMap ℤ K)).rootMultiplicity a := by
    rw [← hmap V, ← Polynomial.eq_rootMultiplicity_map e.injective a]
  have Uimage {z : ℂ} (hz : (U.map (algebraMap ℤ ℂ)).rootMultiplicity z ≠ 0) :
      ∃ a : K, e a = z := by
    have H : ((U.map (algebraMap ℤ K)).map e).IsRoot z := by
      rw [hmap]
      by_contra hh
      exact hz (rootMultiplicity_eq_zero hh)
    exact (IsAlgClosed.splits (U.map (algebraMap ℤ K))).mem_range_of_isRoot
      ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ K) Int.cast_injective).mpr hu) H
  refine ⟨U,hU0,?_,?_,?_⟩
  · intro z hz
    by_cases hz0 : z = 0
    · subst z
      have hh := (han 0 hz).analyticOrderAt_eq_zero.mpr (by rw [hF0]; exact one_ne_zero)
      have HU := (htransfer U 0).trans (hup 0)
      simpa only [map_zero, hμ0, hh, ENat.toNat_zero] using HU
    by_cases hi : ∃ a : K, e a = z
    · obtain ⟨a,rfl⟩ := hi
      have ha : a ≠ 0 := by intro h; exact hz0 (by rw [h,map_zero])
      rw [htransfer, hup, hanal e a ha hz]
    · have hnot : F z ≠ 0 := by
        intro hbad
        obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq z hk
        have hnorm : ‖y‖ < 1 := by
          by_contra! h
          rw [←hy,norm_pow] at hz
          linarith [one_le_pow₀ h (n:=k)]
        have hy0 : y ≠ 0 := by intro h; exact hz0 (by rw [←hy,h,zero_pow hk.ne'])
        have hpos : analyticOrderAt F z ≠ 0 := by
          exact fun h => ((han z hz).analyticOrderAt_eq_zero.mp h) hbad
        have H := hrec y hnorm hy0
        rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at H
        have hmpos : 0 < (m • analyticOrderAt F z) :=
          nsmul_pos (bot_lt_iff_ne_bot.mpr hpos) hm.ne'
        have hq : (Q.map (algebraMap ℤ ℂ)).IsRoot y := by
          by_contra hq
          rw [rootMultiplicity_eq_zero hq, Nat.cast_zero] at H
          exact (ne_of_gt (lt_of_lt_of_le hmpos (le_add_of_nonneg_right bot_le))) H.symm
        have hh : (P.map e).IsRoot y := by rwa [hmap]
        obtain ⟨b,hb⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot hP hh
        exact hi ⟨b^k, by rw [map_pow,hb,hy]⟩
      rw [(han z hz).analyticOrderAt_eq_zero.mpr hnot, ENat.toNat_zero]
      by_contra hh
      exact hi (Uimage hh)
  · intro z hz
    by_contra hh
    obtain ⟨a,rfl⟩ := Uimage hh
    rw [htransfer, hup] at hh
    have H := (hint a hh).1
    apply hz
    exact ⟨(map_ne_zero e).mpr H.1,
      fun n hn he => H.2 n hn (e.injective (by simpa only [map_pow,map_one] using he))⟩

  · intro y hy
    by_cases h : ∃ a : K, e a = y
    · obtain ⟨a,rfl⟩ := h
      have ha : IsNontorsionPoint a := by
        refine ⟨fun hz => hy.1 (by rw [hz,map_zero]), ?_⟩
        intro n hn he
        exact hy.2 n hn (by rw [← map_pow, he, map_one])
      simp only [← map_pow, htransfer, hup]
      exact hrel a ha
    · have hresult : (Q.map (algebraMap ℤ ℂ)).rootMultiplicity y = 0 := by
        apply rootMultiplicity_eq_zero
        intro hroot
        rw [← hmap] at hroot
        exact h ((IsAlgClosed.splits P).mem_range_of_isRoot hP hroot)
      have hUresult (t : ℕ) (ht : 0 < t) :
          (U.map (algebraMap ℤ ℂ)).rootMultiplicity (y^t) = 0 := by
        by_contra hm
        obtain ⟨a,ha⟩ := Uimage hm
        have hn : (X^t - C a : K[X]) ≠ 0 := by
          intro h0
          have hp := congrArg (fun V : K[X] => V.coeff t) h0
          simp [coeff_X_pow, coeff_C, ht.ne'] at hp
        have hroot : ((X^t - C a : K[X]).map e).IsRoot y := by
          simp [IsRoot,ha]
        exact h ((IsAlgClosed.splits (X^t - C a : K[X])).mem_range_of_isRoot hn hroot)
      rw [hresult, hUresult k hk]
      rw [mul_zero, zero_add]
      exact Finset.sum_eq_zero (fun i _ => hUresult (w i) (hk.trans (hw i)))

#print axioms exists_Z_disk_divisor
end KiwiLean.P3a
