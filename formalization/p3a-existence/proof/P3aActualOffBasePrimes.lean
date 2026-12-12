import P3aOffBaseOrders
import P3aActualNumeratorOrders
import MahlerIteratedRootFixing
import ResidueExcessSum

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- Prime valuations outside the common Mahler base satisfy the prescribed
semigroup condition for the actual eventual constant, not just for an
individual root order. -/
theorem normalized_counts_off_base_prime_necessity {ι : Type*} [Fintype ι]
    (hd : 1 < Fintype.card ι) (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (A : Set ℕ) (hA : 0 ∈ A) (N c : ℕ) (hc : 0 < c)
    (hcount : ∀ n ≥ N, repCount w A n = c) :
    ∃ (b : ℕ) (e : ι → ℕ), 1 < b ∧ (∀ i, w i = b ^ e i) ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ b →
        ∃ a v : ℕ, c.factorization p = Fintype.card ι*a+(Fintype.card ι-1)*v := by
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  obtain ⟨b,m,β,hβ,e,M,K,G,hb,hm,he,_,hweights,hM0,hG0,hM,hG⟩ :=
    normalized_counts_have_polynomial_mahler_form hd w hw A hA N c hc hcount
  obtain ⟨Q,D,u,hQ0,hQ,hord,hmass⟩ :=
    normalized_counts_have_numerator_orders w hw A hA N c hc hcount
  have hMne : M ≠ 0 := by intro h; simp [h] at hM0
  refine ⟨b,e,hb,hweights,fun p hp hpb => ?_⟩
  let d := Fintype.card ι
  have hcop : b.Coprime p := (hp.coprime_iff_not_dvd.mpr hpb).symm
  have hD (j : ℕ) : ∃ a v : ℕ, D.count (p^(j+1)) = d*a+(d-1)*v := by
    let n := p^(j+1)
    have hn : 1<n := one_lt_pow₀ hp.one_lt (by omega)
    have hβn : β.Coprime n := by
      rw [he]
      exact (hcop.pow_left m).pow_right (j+1)
    obtain ⟨J,hJ,hfix⟩ := exists_iterate_fixing_all_primitive_roots (by omega : 0 < n) hβn
    obtain ⟨K',hK'⟩ := polynomial_mahler_iterate (by omega : β ≠ 0) (G:ℤ⟦X⟧) K hG J
    let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
    have hWi (i : ι) : (w i).Coprime n := by
      rw [hweights]
      exact (hcop.pow_left (e i)).pow_right (j+1)
    have H := actual_mahler_off_base_order w hw A hA N c hc hcount
      (one_lt_pow₀ hβ hJ.ne') hn hWi hfix G K' M Q hMne hQ0 hG0 hK' hM hQ hζ
    rw [hord n ζ (by omega) hζ] at H
    exact H
  let L := D.toFinset.sup id
  choose a v hv using hD
  have hs := sum_prime_power_counts D hp (L := L)
    (fun n hn => Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hn))
  have hmassp := hmass p hp
  rw [←hs] at hmassp
  refine ⟨u.factorization p + ∑ j ∈ Finset.range L, a j, ∑ j ∈ Finset.range L, v j, ?_⟩
  rw [hmassp]
  simp_rw [hv,Finset.sum_add_distrib,←Finset.mul_sum,mul_add]
  simp only [d,add_assoc]

#print axioms normalized_counts_off_base_prime_necessity
end KiwiLean.P3a
