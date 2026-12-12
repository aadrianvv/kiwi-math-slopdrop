import BoundedActualEuler
namespace KiwiLean.P3a
open ArithmeticFunction Polynomial
open scoped BigOperators

theorem finite_euler_prime_set {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1)
    (e : ArithmeticFunction ℤ)
    (he : (∑ i, divisorDelta (w i) (hw i).ne' 1) * e = eulerPacket E hE) :
    ∃ S : Finset ℕ, (∀ p∈S,p.Prime) ∧ (∀ i,(w i).primeFactors⊆S) ∧
      (∀ a∈E,a.1.primeFactors⊆S) ∧
      ∀ n : ℕ, ¬n.primeFactors ⊆ S → e n=0 := by
  classical
  let S := (Finset.univ.biUnion (fun i : ι => (w i).primeFactors)) ∪
    (E.toFinset.biUnion fun a => a.1.primeFactors)
  have hi (i : ι) : (w i).primeFactors⊆S := fun _ hp =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩)
  have ha (a : ℕ×ℤ) (ha : a∈E) : a.1.primeFactors⊆S := fun _ hp =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Multiset.mem_toFinset.mpr ha,hp⟩)
  refine ⟨S,?_,hi,ha,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨i,_,hh⟩ := Finset.mem_biUnion.mp h
      exact (Nat.mem_primeFactors.mp hh).1
    · obtain ⟨a,_,hh⟩ := Finset.mem_biUnion.mp h
      exact (Nat.mem_primeFactors.mp hh).1
  · intro n hn
    obtain ⟨p,hp,hps⟩ : ∃ p, p∈n.primeFactors ∧ p∉S := by
      by_contra! h
      exact hn (fun p hp => h p hp)
    obtain ⟨hprime,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    apply dirichlet_excludes_external_prime w hw e _ he hprime _ _ n hpn
    · exact fun i hh => hps (hi i (hprime.mem_primeFactors hh (hw i).ne'))
    · intro m hm
      rw [eulerPacket_apply]
      have hzero (a : ℕ×ℤ) (h : a∈E) : (if m=a.1 then a.2 else 0)=0 := by
        apply ite_eq_right
        intro he'
        exact hps (ha a h (hprime.mem_primeFactors (he' ▸ hm) (hE a h).ne'))
      have H : E.map (fun a => if m=a.1 then a.2 else 0) = E.map (fun _ => (0:ℤ)) :=
        Multiset.map_congr rfl hzero
      rw [H]
      simp

set_option maxHeartbeats 1500000 in
/-- Starting with the actual constant representation counts, there is one
normalized analytic quotient and its integral Euler exponents are
uniformly bounded and supported on a fixed finite set of primes. -/
theorem normalized_counts_bounded_euler {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i,0<w i) (A : Set ℕ) (hA : 0∈A)
    (N C : ℕ) (hc : 0<C) (hcount : ∀ n≥N,repCount w A n=C) :
    ∃ (U R : ℤ[X]) (H : ℂ→ℂ) (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1)
      (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1) (S : Finset ℕ) (M : ℝ),
      U.coeff 0=1 ∧ R.coeff 0=1 ∧ R.eval 1≠0 ∧ H 0=1 ∧
      characteristicSeries A = (U : PowerSeries ℤ)*B ∧
      (∀ z, ‖z‖<1 → AnalyticAt ℂ H z ∧ H z≠0 ∧
        evalAbsSeries (characteristicSeries A) z = U.eval₂ (algebraMap ℤ ℂ) z*H z ∧
        (1-z)*(∏ i,H (z^w i)) = R.eval₂ (algebraMap ℤ ℂ) z) ∧
      (E.map eulerBinomial).prod = algebraMap ℤ[X] (RatFunc ℤ) R /
        algebraMap ℤ[X] (RatFunc ℤ) (1-X) ∧
      (E.map Prod.snd).sum = -1 ∧ 0≤M ∧
      (∀ p∈S,p.Prime) ∧ (∀ i,(w i).primeFactors⊆S) ∧ (∀ a∈E,a.1.primeFactors⊆S) ∧
      (∑ i, divisorDelta (w i) (hw i).ne' 1) *
        integralEulerExponent (formalUnitOfSeries B hB) = eulerPacket E hE ∧
      (∀ n : ℕ, ¬n.primeFactors ⊆ S → integralEulerExponent (formalUnitOfSeries B hB) n=0) ∧
      (∀ n, |(integralEulerExponent (formalUnitOfSeries B hB) n:ℝ)|≤M) ∧
      (∃ f : (S→ℕ)→ℝ, (∀ v, -((Fintype.card ι : ℝ)⁻¹)≤f v) ∧
        ∀ v, (∑ i,f (v-valuationVector S (w i))) =
        ((E.map (fun a => if v≤valuationVector S a.1 then a.2 else 0)).sum:ℝ)) := by
  classical
  obtain ⟨U,R,H,B,hU0,hR0,hR1,hH0,hB,hQB,hProd,hRt,hH,hUt⟩ :=
    normalized_counts_cyclotomic_reduction w hw A hA N C hc hcount
  obtain ⟨E,hE,hEtotal,hEf,hEr⟩ := torsion_quotient_joint_euler R hR0 hR1 hRt
  let e := integralEulerExponent (formalUnitOfSeries B hB)
  have he : (∑ i, divisorDelta (w i) (hw i).ne' 1) * e = eulerPacket E hE :=
    formal_unit_Euler_equation w hw R hR0 B hB E hE hEf hProd
  obtain ⟨S,hS,hW,hES,heS⟩ := finite_euler_prime_set w hw E hE e he
  obtain ⟨g,M,hM,hg,hg1,hge⟩ :=
    exists_normalized_angular_profile w hw A hA N C hc hcount U R H hU0 hR0 hH hUt
  obtain ⟨f,_,hfb,hf⟩ := exists_radial_order_profile w R hR0 E hE hEr g M _ hg hg1 hge
  have Hbound := valuation_euler_bound_from_packet w hw S hS hW E hE hES e he f M
    (fun n hn => (hfb n hn).1) hf
  let M' := (2:ℝ)^Fintype.card S*M
  have hM' : 0≤M' := by positivity
  refine ⟨U,R,H,B,hB,E,hE,S,M',hU0,hR0,hR1,hH0,hQB,hH,hEr,hEtotal,hM',hS,hW,hES,he,heS,?_,?_⟩
  · intro n
    change |(e n:ℝ)|≤M'
    by_cases hn : n=0
    · simpa [hn] using hM'
    by_cases hs : n.primeFactors⊆S
    · rw [←valuationProduct_vector S hn hs]
      exact Hbound _
    · rw [heS _ hs]
      simpa using hM'
  · exact ⟨fun v => f (valuationProduct S v),
      fun v => (hfb _ (valuationProduct_pos S hS v)).2,
      radial_order_on_valuation_lattice w hw S hS E hE f hf⟩

#print axioms normalized_counts_bounded_euler
end KiwiLean.P3a
