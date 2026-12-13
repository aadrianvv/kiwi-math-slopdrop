import KiwiLean.P11a.DivisorWitness
import KiwiLean.P11a.PrimeIndex

/-! Lower bound for the actual interval-divisor counting function by counting prime tuples. -/

namespace KiwiLean.P11a

/-- Positive integers up to `x` that have exactly `k` divisors in `(y, z]`. -/
def counted (k x y z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun n => (intervalDivisors n y z).card = k)

/-- All valid first-endpoint prime tuples give distinct integers counted by `H₁₁`. -/
theorem firstEndpoint_card_le {x y z : ℕ} (T : Finset (ℕ × ℕ))
    (hy : 2^10 ≤ y)
    (hT : ∀ t ∈ T, t.1.Prime ∧ t.2.Prime ∧ y < t.1 ∧ 2^10 * t.1 ≤ z ∧
      z < t.2 ∧ 2^10 * t.1 * t.2 ≤ x) :
    T.card ≤ (counted 11 x y z).card := by
  let f : ℕ × ℕ → ℕ := fun t => 2^10 * t.1 * t.2
  have inj : Set.InjOn f (↑T : Set (ℕ × ℕ)) := by
    intro t ht r hr he
    obtain ⟨hp,hq,_,h₁,h₂,_⟩ := hT t ht
    obtain ⟨hp',hq',_,h₁',h₂',_⟩ := hT r hr
    have th : t.1 ≤ z :=
      (Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2 ^ 10) hp.pos)
        (Nat.dvd_mul_left _ _)).trans h₁
    have rh : r.1 ≤ z :=
      (Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2 ^ 10) hp'.pos)
        (Nat.dvd_mul_left _ _)).trans h₁'
    have h := firstEndpoint_injective hp hp' hq hq' (by omega) (by omega) he
    exact Prod.ext h.1 h.2
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hp,hP,htp,htz,hzP,htx⟩ := hT t ht
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2 ^ 10) hp.pos) hP.pos, htx⟩,
      firstEndpoint_eleven hp hP hy htp htz hzP⟩

/-- Prime tuples in the second endpoint: two small, two medium, one large. -/
abbrev LargeTuple := ℕ × ℕ × ℕ × ℕ × ℕ

/-- All valid second-endpoint prime tuples give distinct integers counted by `H₁₁`. -/
theorem secondEndpoint_card_le {x y z : ℕ} (T : Finset LargeTuple)
    (hy : 1 ≤ y)
    (hT : ∀ a b u v P, (a,b,u,v,P) ∈ T →
      a.Prime ∧ b.Prime ∧ u.Prime ∧ v.Prime ∧ P.Prime ∧ a < b ∧ u < v ∧
      y < a ∧ a*b < u ∧ a*b*v ≤ z ∧ z < u*v ∧ z < P ∧ a*b*(u*v)*P ≤ x) :
    T.card ≤ (counted 11 x y z).card := by
  let f : LargeTuple → ℕ := fun (a,b,u,v,P) => a*b*(u*v)*P
  have inj : Set.InjOn f (↑T : Set LargeTuple) := by
    rintro ⟨a,b,u,v,P⟩ ht ⟨a',b',u',v',P'⟩ hr he
    obtain ⟨ha,hb,hu,hv,hP,hab,huv,_,hsmall,hbig,_,hzP,_⟩ := hT a b u v P ht
    obtain ⟨ha',hb',hu',hv',hP',hab',huv',_,hsmall',hbig',_,hzP',_⟩ := hT a' b' u' v' P' hr
    have hb0 := Nat.le_of_dvd (Nat.mul_pos ha.pos hb.pos) (Nat.dvd_mul_left b a)
    have hv0 := (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hv.pos)
      (Nat.dvd_mul_left v (a*b))).trans hbig
    have hb0' := Nat.le_of_dvd (Nat.mul_pos ha'.pos hb'.pos) (Nat.dvd_mul_left b' a')
    have hv0' := (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ha'.pos hb'.pos) hv'.pos)
      (Nat.dvd_mul_left v' (a'*b'))).trans hbig'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := secondEndpoint_injective ha hb hu hv hP ha' hb' hu' hv' hP'
      ⟨by omega,by omega,by omega,by omega⟩ ⟨by omega,by omega,by omega,by omega⟩ he
    rfl
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨⟨a,b,u,v,P⟩,ht,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨ha,hb,hu,hv,hP,hab,huv,hya,hsmall,hbig,hzuv,hzP,htx⟩ := hT a b u v P ht
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) (Nat.mul_pos hu.pos hv.pos)) hP.pos, htx⟩,
      secondEndpoint_eleven ha hb hu hv hP hab huv hy hya hsmall hbig hzuv hzP⟩

#print axioms firstEndpoint_card_le
#print axioms secondEndpoint_card_le

end KiwiLean.P11a
