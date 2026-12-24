import P3aActualStateSharpBound
import MahlerStateRootOrders
import PrimitiveStateMultiplicity
import ExactP3aFiniteKernel

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- At every primitive root of the same order, a single normalization of
the polynomial Mahler multiplier is integral and obeys the sharp bound. -/
theorem actual_mahler_common_primitive_eigenvalue {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N c : ℕ) (hc : 0 < c) (hcount : ∀ n ≥ N, repCount w A n = c)
    {β : ℕ} (hβ : 1 < β) (G : (ℤ⟦X⟧)ˣ) (K M : ℤ[X]) (hM0 : M ≠ 0)
    (hG : (G:ℤ⟦X⟧)=(K:ℤ⟦X⟧)*PowerSeries.expand β (by omega) (G:ℤ⟦X⟧))
    (hM : characteristicSeries A = (M:ℤ⟦X⟧)*(G:ℤ⟦X⟧))
    {n : ℕ} (hn : 0 < n) (hfix : ∀ ζ : ℂ, IsPrimitiveRoot ζ n → ζ^β = ζ) :
    ∃ m : ℕ, ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
      m ≤ (M.map (algebraMap ℤ ℂ)).rootMultiplicity ζ ∧
      IsIntegral ℤ ((K.map (algebraMap ℤ ℂ)).eval ζ / (β:ℂ)^m) ∧
      ‖(K.map (algebraMap ℤ ℂ)).eval ζ / (β:ℂ)^m‖ ≤ (β:ℝ)^((Fintype.card ι : ℝ)⁻¹) := by
  let f := algebraMap ℤ ℂ
  have hβ0 : 0 < β := by omega
  have hbool : BooleanSeries ((M:ℤ⟦X⟧)*(G:ℤ⟦X⟧)) := by
    rw [←hM]
    intro t
    simp only [characteristicSeries,PowerSeries.coeff_mk]
    split <;> simp
  let S : Set ℤ[X] := {P | MahlerReachable β K M P}
  let : Finite S := Set.finite_coe_iff.mp
    (finite_reachable_mahler_states β hβ G K M hG hbool)
  let δ (P : S) (j : Fin β) : S :=
     ⟨digitSectionPolynomial β j.val (P.val*K),MahlerReachable.step P.property j.val j.isLt⟩
  let iM : S := ⟨M,MahlerReachable.start⟩
  have hSome : ∃ P : S, P.val ≠ 0 := ⟨iM,hM0⟩
  have hdata (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) :=
    mahler_finite_state_root_orders hβ0 (hζ.isUnit hn.ne').ne_zero (hfix ζ hζ)
      (hζ.isIntegral hn) Subtype.val K δ hSome (fun _ _ => rfl)
  let ζ₀ : ℂ := Complex.exp (2*Real.pi*Complex.I/n)
  have hζ₀ : IsPrimitiveRoot ζ₀ n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨m,hmin,⟨P₀,hP₀,hm₀⟩,_⟩ := hdata ζ₀ hζ₀
  refine ⟨m,fun ζ hζ => ?_⟩
  have hζnorm : ‖ζ‖=1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn.ne'
  have hζ0 := (hζ.isUnit hn.ne').ne_zero
  have hβζ : ζ^(β-1) = 1 := by
    apply mul_right_cancel₀ hζ0
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ β),hfix ζ hζ,one_mul]
  have hmin' (P : S) (hp : P.val ≠ 0) : m ≤ (P.val.map f).rootMultiplicity ζ := by
    rw [integer_polynomial_primitive_multiplicity hn hζ hζ₀]
    exact hmin P hp
  have heq : m = (P₀.val.map f).rootMultiplicity ζ := by
    rw [integer_polynomial_primitive_multiplicity hn hζ hζ₀]
    exact hm₀
  obtain ⟨m',hmin'',⟨P',hP',hm'⟩,hint⟩ := hdata ζ hζ
  have heq' : m' = m := (heq ▸ hmin'' P₀ hP₀).antisymm (hm' ▸ hmin' P' hP')
  refine ⟨hmin' iM hM0,?_,?_⟩
  · simpa only [heq',hβζ,mul_one] using hint
  · have hb := normalized_mahler_state_sharp_bound w hw A hA N c hc hcount hβ
      (G:ℤ⟦X⟧) K M P₀.val hP₀ hG hM P₀.property hζnorm (hfix ζ hζ)
    change m = (P₀.val.map (algebraMap ℤ ℂ)).rootMultiplicity ζ at heq
    simpa only [←heq,hβζ,mul_one] using hb

#print axioms actual_mahler_common_primitive_eigenvalue
end KiwiLean.P3a
