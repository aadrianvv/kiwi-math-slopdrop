import FiniteEulerNumerator
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

noncomputable def packetPolynomial (a : ℕ×ℤ) (neg : Bool) : ℤ[X] :=
  (1-X^a.1)^((if neg then -a.2 else a.2).toNat)

theorem packetPolynomial_nonzero (a : ℕ×ℤ) (ha : 0<a.1) (neg : Bool) :
    packetPolynomial a neg ≠ 0 := by
  intro h
  have H := congrArg (fun P : ℤ[X] => P.eval 0) h
  simp [packetPolynomial,zero_pow ha.ne'] at H

theorem finiteEuler_cross_product (R : ℤ[X]) (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E, 0<a.1)
    (h : (E.map eulerBinomial).prod = algebraMap ℤ[X] (RatFunc ℤ) R /
        algebraMap ℤ[X] (RatFunc ℤ) (1-X)) :
    R*(E.map (packetPolynomial · true)).prod =
      (1-X)*(E.map (packetPolynomial · false)).prod := by
  let f := algebraMap ℤ[X] (RatFunc ℤ)
  have he : ∀ E : Multiset (ℕ×ℤ), (∀ a∈E,0<a.1) →
    (E.map eulerBinomial).prod =
      f (E.map (packetPolynomial · false)).prod / f (E.map (packetPolynomial · true)).prod := by
    intro E
    induction E using Multiset.induction_on with
    | empty => intro; simp
    | cons a E ih =>
      intro h
      rw [Multiset.map_cons, Multiset.prod_cons,
        ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)),
        Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul]
      have hp : a.2 = (a.2.toNat : ℤ) - ((-a.2).toNat : ℤ) := by omega
      have hB : f (1-X^a.1) ≠ 0 := by
        apply (IsFractionRing.to_map_eq_zero_iff).not.mpr
        simpa [packetPolynomial] using packetPolynomial_nonzero (a.1,1)
          (h a (Multiset.mem_cons_self _ _)) false
      have hfactor : eulerBinomial a = f (packetPolynomial a false) / f (packetPolynomial a true) := by
        change f (1-X^a.1)^a.2 = _
        calc
          _ = f (1-X^a.1)^((a.2.toNat : ℤ)-((-a.2).toNat : ℤ)) :=
            congrArg (fun z : ℤ => f (1-X^a.1)^z) hp
          _ = _ := by
            rw [zpow_natCast_sub_natCast₀ hB]
            simp [packetPolynomial]
      rw [hfactor,div_mul_div_comm]
  have hz : f (1-X) ≠ 0 := by
    apply (IsFractionRing.to_map_eq_zero_iff).not.mpr
    intro h
    have H := congrArg (fun P : ℤ[X] => P.eval 0) h
    simp at H
  have hp : (E.map (packetPolynomial · true)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨a,ha,hh⟩ := Multiset.mem_map.mp hz
    exact packetPolynomial_nonzero a (hE a ha) true hh
  have hpn : f (E.map (packetPolynomial · true)).prod ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff).not.mpr hp
  have H := ((div_eq_div_iff hpn hz).mp ((he E hE).symm.trans h)).symm
  apply (IsFractionRing.injective ℤ[X] (RatFunc ℤ))
  rw [map_mul,map_mul, mul_comm (f (1-X))]
  exact H

theorem rootMultiplicity_one_sub_pow {ζ : ℂ} (hζ : ζ≠0) {k : ℕ} (hk : 0<k) :
    (1-X^k : ℂ[X]).rootMultiplicity ζ = if ζ^k=1 then 1 else 0 := by
  classical
  have hLp : (X-1 : ℂ[X]) ≠ 0 := by simpa only [C_1] using (X_sub_C_ne_zero (1:ℂ))
  have hL : (1-X^k : ℂ[X]) = C (-1) * ((X-1 : ℂ[X]).comp (X^k)) := by
    rw [sub_comp,X_comp,one_comp,C_neg,C_1]
    ring
  have hn : (1-X^k : ℂ[X]) ≠ 0 := by
    intro he
    have H := congrArg (fun P : ℂ[X] => P.eval 0) he
    simp [zero_pow hk.ne'] at H
  rw [hL] at hn
  rw [hL,rootMultiplicity_mul hn,rootMultiplicity_C,zero_add,
    rootMultiplicity_comp_X_pow _ hLp hk hζ,← C_1,rootMultiplicity_X_sub_C]

theorem rootMultiplicity_multiset (S : Multiset ℂ[X]) (hs : ∀ P∈S, P≠0) (ζ : ℂ) :
    S.prod.rootMultiplicity ζ = (S.map (fun p => p.rootMultiplicity ζ)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons P S ih =>
    rw [Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons]
    have hs' (Q : ℂ[X]) (h : Q ∈ S) : Q ≠ 0 := hs Q (Multiset.mem_cons_of_mem h)
    have H : S.prod ≠ 0 := Multiset.prod_ne_zero (fun hh => hs' _ hh rfl)
    rw [rootMultiplicity_mul (mul_ne_zero (hs P (Multiset.mem_cons_self _ _)) H),ih hs']

/-- The order at a primitive n-th root of the reduced rational numerator is
the Euler tail over indices divisible by n, including the pole at one. -/
theorem torsion_quotient_order_euler_tail (R : ℤ[X]) (hR0 : R.coeff 0=1)
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E, 0<a.1)
    (h : (E.map eulerBinomial).prod = algebraMap ℤ[X] (RatFunc ℤ) R /
      algebraMap ℤ[X] (RatFunc ℤ) (1-X))
    {n : ℕ} (hn : 0<n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    ((R.map (algebraMap ℤ ℂ)).rootMultiplicity ζ : ℤ) - (if n=1 then 1 else 0) =
      (E.map (fun a => if n∣a.1 then a.2 else 0)).sum := by
  classical
  let f := algebraMap ℤ ℂ
  have hζ0 : ζ≠0 := hζ.ne_zero hn.ne'
  have he := finiteEuler_cross_product R E hE h
  have hmap := congrArg (Polynomial.map f) he
  rw [Polynomial.map_mul,Polynomial.map_mul, Polynomial.map_sub,Polynomial.map_one,map_X,
    Polynomial.map_multiset_prod,Polynomial.map_multiset_prod,Multiset.map_map,Multiset.map_map] at hmap
  let G (t : Bool) (a : ℕ×ℤ) := (packetPolynomial a t).map f
  have hG (t : Bool) (a : ℕ×ℤ) (ha : a∈E) : G t a≠0 :=
    (Polynomial.map_ne_zero_iff (f:=f) Int.cast_injective).mpr (packetPolynomial_nonzero a (hE a ha) t)
  have hp (t : Bool) : ∀ P∈E.map (G t), P≠0 := by
    intro P hP
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hP
    exact hG t a ha
  have hprod (t : Bool) : (E.map (G t)).prod≠0 := Multiset.prod_ne_zero fun hh => hp t _ hh rfl
  have hRm : R.map f≠0 := by
    intro hz
    have H := congrArg (fun P : ℂ[X] => P.coeff 0) hz
    rw [coeff_map,hR0,map_one,coeff_zero] at H
    exact one_ne_zero H
  have hX1 : (1-X : ℂ[X]) ≠0 := by
    intro hz
    have H := congrArg (fun P : ℂ[X] => P.eval 0) hz
    simp at H
  change R.map f*(E.map (G true)).prod = (1-X)*(E.map (G false)).prod at hmap
  have H := congrArg (fun P : ℂ[X] => P.rootMultiplicity ζ) hmap
  rw [rootMultiplicity_mul (mul_ne_zero hRm (hprod true)),
     rootMultiplicity_mul (mul_ne_zero hX1 (hprod false)),
     rootMultiplicity_multiset _ (hp true),rootMultiplicity_multiset _ (hp false),
     Multiset.map_map,Multiset.map_map,
     ← pow_one (X : ℂ[X]),rootMultiplicity_one_sub_pow hζ0 Nat.one_pos] at H
  simp only [hζ.pow_eq_one_iff_dvd,Nat.dvd_one] at H
  have hcoeff (t : Bool) (a : ℕ×ℤ) (ha : a∈E) : (G t a).rootMultiplicity ζ =
      if n∣a.1 then (if t then -a.2 else a.2).toNat else 0 := by
    unfold G packetPolynomial
    rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,map_X,
      rootMultiplicity_pow_nonzero _]
    · rw [rootMultiplicity_one_sub_pow hζ0 (hE a ha)]
      simp only [hζ.pow_eq_one_iff_dvd]
      split_ifs <;> simp
    · intro he
      have H := congrArg (fun P : ℂ[X] => P.eval 0) he
      simp [zero_pow (hE a ha).ne'] at H
  have hs : ∀ T : Multiset (ℕ×ℤ), (∀ a∈T,a∈E) →
      ((T.map ((fun P => P.rootMultiplicity ζ) ∘ G false)).sum : ℤ) -
        ((T.map ((fun P => P.rootMultiplicity ζ) ∘ G true)).sum : ℤ) =
      (T.map (fun a => if n∣a.1 then a.2 else 0)).sum := by
    intro T
    induction T using Multiset.induction_on with
    | empty => intro; simp
    | cons a T ih =>
      intro hh
      let F (a : ℕ×ℤ) : ℤ := (G false a).rootMultiplicity ζ
      let B (a : ℕ×ℤ) : ℤ := (G true a).rootMultiplicity ζ
      let V (a : ℕ×ℤ) : ℤ := if n∣a.1 then a.2 else 0
      have Hi : (T.map F).sum-(T.map B).sum=(T.map V).sum :=
        ih (fun b hb => hh b (Multiset.mem_cons_of_mem hb))
      have ha := hh a (Multiset.mem_cons_self _ _)
      have Hterm : F a-B a=V a := by
        dsimp only [F,B,V]
        rw [hcoeff false a ha,hcoeff true a ha]
        simp only [Bool.false_eq_true,ite_false,ite_true]
        split_ifs <;> omega
      change ((a ::ₘ T).map F).sum-((a ::ₘ T).map B).sum=((a ::ₘ T).map V).sum
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,
        Multiset.sum_cons,Multiset.sum_cons]
      linarith
  let AP : ℕ := (E.map ((fun p => p.rootMultiplicity ζ) ∘ G false)).sum
  let AN : ℕ := (E.map ((fun p => p.rootMultiplicity ζ) ∘ G true)).sum
  change (R.map f).rootMultiplicity ζ + AN = (if n=1 then 1 else 0) + AP at H
  have HH := hs E (fun _ h => h)
  have hh : (AP:ℤ) - (AN:ℤ) = (E.map (fun a => if n∣a.1 then a.2 else 0)).sum := by
    dsimp [AP,AN]
    simpa only [Nat.cast_multiset_sum,Multiset.map_map,Function.comp_def] using HH
  change ((R.map f).rootMultiplicity ζ : ℤ) - (if n=1 then 1 else 0) = _
  rw [← hh]
  split_ifs at H ⊢ <;> omega

#print axioms torsion_quotient_order_euler_tail
end KiwiLean.P3a
