import P3aActualIntegralMultipliers
import P3aActualWeightedMultiplier
import MahlerIntegralProduct

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- The order at a primitive root coprime to every weight is a nonnegative
combination of the number of weights and one less than that number. -/
theorem actual_mahler_off_base_order {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N c : ℕ) (hc : 0 < c) (hcount : ∀ n ≥ N, repCount w A n = c)
    {β n : ℕ} (hβ : 1 < β) (hn : 1 < n) (hcop : ∀ i, (w i).Coprime n)
    (hfix : ∀ ζ : ℂ, IsPrimitiveRoot ζ n → ζ^β = ζ)
    (G : (ℤ⟦X⟧)ˣ) (K M Q : ℤ[X]) (hM0 : M ≠ 0) (hQ0 : Q ≠ 0)
    (hG0 : PowerSeries.constantCoeff (G:ℤ⟦X⟧)=1)
    (hG : (G:ℤ⟦X⟧)=(K:ℤ⟦X⟧)*PowerSeries.expand β (by omega) (G:ℤ⟦X⟧))
    (hM : characteristicSeries A = (M:ℤ⟦X⟧)*(G:ℤ⟦X⟧))
    (hQ : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
          (Q:ℤ⟦X⟧)) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ∃ a b : ℕ, (Q.map (algebraMap ℤ ℂ)).rootMultiplicity ζ =
      Fintype.card ι * a + (Fintype.card ι - 1) * b := by
  let d := Fintype.card ι
  let q := (Q.map (algebraMap ℤ ℂ)).rootMultiplicity ζ
  let l := (M.map (algebraMap ℤ ℂ)).rootMultiplicity ζ
  obtain ⟨m,hm⟩ := actual_mahler_common_primitive_eigenvalue w hw A hA N c hc hcount hβ
    G K M hM0 hG hM (by omega : 0 < n) hfix
  have hml : m ≤ l := (hm ζ hζ).1
  let u (i : ι) := (K.map (algebraMap ℤ ℂ)).eval (ζ^(w i)) / (β:ℂ)^m
  have HP := actual_weighted_multiplier_product w hw (by omega : 0 < β) hn hcop hζ (hfix ζ hζ)
    (characteristicSeries A) (G:ℤ⟦X⟧) M K Q hM0 hQ0 hG0 hM hG hQ
  change _ = (β : ℂ)^((d : ℤ)*(l : ℤ)-(q : ℤ)) at HP
  let e : ℤ := (d : ℤ)*((l:ℤ)-(m:ℤ))-(q:ℤ)
  have he : (∏ i, u i) = (β : ℂ)^e := by
    have hβC : (β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [u,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,←pow_mul,HP]
    rw [←zpow_natCast (β : ℂ) (m*d),←zpow_sub₀ hβC]
    congr 1
    unfold e
    push_cast
    ring
  have h01 := integral_mahler_product_exponent hβ u e
    (fun i => (hm _ (hζ.pow_of_coprime _ (hcop i))).2.1)
    (fun i => (hm _ (hζ.pow_of_coprime _ (hcop i))).2.2) he
  let k := l-m
  have hk : (k : ℤ) = (l : ℤ)-(m : ℤ) := Int.ofNat_sub hml
  dsimp only [e] at h01
  rw [←hk] at h01
  change ((d : ℤ)*(k : ℤ)-(q : ℤ)) = 0 ∨ ((d : ℤ)*(k : ℤ)-(q : ℤ)) = 1 at h01
  rcases h01 with h0|h1
  · refine ⟨k,0,?_⟩
    have H : (q : ℤ) = (d : ℤ)*(k : ℤ) := by linarith
    have HH : q = d*k := by exact_mod_cast H
    simpa [d,q] using HH
  · have H : (q : ℤ)+1 = (d : ℤ)*(k : ℤ) := by linarith
    have HH : q+1 = d*k := by exact_mod_cast H
    have hk0 : k ≠ 0 := by intro h; simp [h] at HH
    have hd0 : 1 ≤ d := Fintype.card_pos
    refine ⟨k-1,1,?_⟩
    change q = d * (k-1)+(d-1)*1
    have He : d*k = d*(k-1)+d := by
      have hk1 : k-1+1=k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      calc
        d*k = d*(k-1+1) := congrArg (d * ·) hk1.symm
        _ = _ := by ring
    rw [He] at HH
    omega

#print axioms actual_mahler_off_base_order
end KiwiLean.P3a
