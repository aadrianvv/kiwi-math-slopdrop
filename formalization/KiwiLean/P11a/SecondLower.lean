import KiwiLean.P11a.LowerCount
import KiwiLean.P11a.PrimePairs

/-! Count the five-prime tuples in the second endpoint. -/

namespace KiwiLean.P11a
open Finset Filter Real
open scoped BigOperators

private def block (a b : ℕ × ℕ) : ℕ := a.1 * a.2 * (b.1 * b.2)

/-- The weighted lower estimate after the two prime pair intervals have
been chosen. The last prime is counted in an actual dyadic interval. -/
theorem secondEndpoint_weighted_lower {x y z : ℕ} {S M : Finset ℕ} {X₀ : ℝ}
    (hSupply : ∀ X ≥ X₀, X / (4 * log X) ≤ ((intervalPrimes (X/2) X).card : ℝ))
    (hy : 1 ≤ y) (hS : ∀ p ∈ S, p.Prime) (hM : ∀ p ∈ M, p.Prime)
    (hsize : ∀ a ∈ increasingPairs S, ∀ b ∈ increasingPairs M,
      y < a.1 ∧ a.1*a.2 < b.1 ∧ a.1*a.2*b.2 ≤ z ∧ z < b.1*b.2 ∧
        (z : ℝ) < (x : ℝ) / (block a b : ℝ) / 2 ∧
        X₀ ≤ (x : ℝ) / (block a b : ℝ)) :
    (x : ℝ) / (4 * log x) * (pairMass S * pairMass M) ≤ (counted 11 x y z).card := by
  let U := increasingPairs S ×ˢ increasingPairs M
  let T := U.sigma (fun t => lastPrimes x (block t.1 t.2))
  let f : ((_ : (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) ↪ LargeTuple :=
    ⟨fun t => (t.1.1.1,t.1.1.2,t.1.2.1,t.1.2.2,t.2), by
      rintro ⟨⟨⟨a,b⟩,⟨u,v⟩⟩,P⟩ ⟨⟨⟨a',b'⟩,⟨u',v'⟩⟩,P'⟩ he
      cases he
      rfl⟩
  have hc := secondEndpoint_card_le (T.map f) hy (by
    intro a b u v P ht
    obtain ⟨⟨⟨⟨a',b'⟩,⟨u',v'⟩⟩,P'⟩, hm, he⟩ := mem_map.mp ht
    change (a',b',u',v',P') = (a,b,u,v,P) at he
    cases he
    obtain ⟨hU,hP⟩ := mem_sigma.mp hm
    obtain ⟨hab,huv⟩ := mem_product.mp hU
    obtain ⟨ha,hb,habt⟩ := mem_increasingPairs.mp hab
    obtain ⟨hu,hv,huvt⟩ := mem_increasingPairs.mp huv
    obtain ⟨hya,habu,habv,hzuv,hzP,_⟩ := hsize _ hab _ huv
    obtain ⟨hP',hlt,hmul⟩ := mem_lastPrimes hP
    exact ⟨hS _ ha,hS _ hb,hM _ hu,hM _ hv,hP',habt,huvt,hya,habu,habv,hzuv,
      by exact_mod_cast hzP.trans hlt,hmul⟩)
  have hl : (x : ℝ) / (4 * log x) * (pairMass S * pairMass M) ≤ (T.card : ℝ) := by
    have hsum : pairMass S * pairMass M = ∑ t ∈ U,
        ((1 : ℝ)/t.1.1 * (1/t.1.2)) * ((1 : ℝ)/t.2.1 * (1/t.2.2)) := by
      dsimp only [U]
      rw [sum_product, pairMass, pairMass, sum_mul_sum]
    rw [hsum, mul_sum, card_sigma, Nat.cast_sum]
    apply sum_le_sum
    intro t ht
    obtain ⟨⟨a,b⟩,⟨u,v⟩⟩ := t
    obtain ⟨hab,huv⟩ := mem_product.mp ht
    obtain ⟨ha,hb,_⟩ := mem_increasingPairs.mp hab
    obtain ⟨hu,hv,_⟩ := mem_increasingPairs.mp huv
    have hm : 0 < block (a,b) (u,v) :=
      Nat.mul_pos (Nat.mul_pos (hS _ ha).pos (hS _ hb).pos)
        (Nat.mul_pos (hM _ hu).pos (hM _ hv).pos)
    obtain ⟨_,_,_,_,hbig,hX⟩ := hsize _ hab _ huv
    have hqa := (hsize (a,b) hab (u,v) huv).1
    have hqv := (hsize (a,b) hab (u,v) huv).2.2.1
    have haz : a ≤ z := (Nat.le_mul_of_pos_right _ (hS _ hb).pos).trans
      ((Nat.le_mul_of_pos_right _ (hM _ hv).pos).trans hqv)
    have hz : (1 : ℝ) ≤ z := by exact_mod_cast hy.trans (hqa.le.trans haz)
    have hh := lastPrimes_card_lower hSupply hm hX (by linarith : 1 < (x : ℝ) / (block (a,b) (u,v) : ℝ))
    unfold block at hh
    push_cast at hh
    convert hh using 1
    · ring
    · rfl
  exact hl.trans (by exact_mod_cast (card_map f).symm.trans_le hc)

private theorem secondEndpoint_geometry {z a b u v : ℕ}
    (hz : 1 < (z : ℝ))
    (ha : (a : ℝ) ≤ (z : ℝ) ^ (1/20 : ℝ))
    (hb : (b : ℝ) ≤ (z : ℝ) ^ (1/20 : ℝ))
    (hu : (z : ℝ) ^ (3/5 : ℝ) < u) (hv : (z : ℝ) ^ (3/5 : ℝ) < v)
    (hu' : (u : ℝ) ≤ (z : ℝ) ^ (7/10 : ℝ)) (hv' : (v : ℝ) ≤ (z : ℝ) ^ (7/10 : ℝ)) :
    a*b < u ∧ a*b*v ≤ z ∧ z < u*v ∧ block (a,b) (u,v) ≤ z^2 := by
  let Z : ℝ := z
  have hp : 0 < Z := by dsimp [Z]; linarith
  have h₁ : 1 ≤ Z := hz.le
  have hab : (a : ℝ)*b ≤ Z ^ (1/10 : ℝ) := calc
    _ ≤ Z ^ (1/20 : ℝ) * Z ^ (1/20 : ℝ) := by gcongr
    _ = _ := by rw [← rpow_add hp]; norm_num
  have habu : (a : ℝ)*b < u :=
    (hab.trans (rpow_le_rpow_of_exponent_le h₁ (by norm_num))).trans_lt hu
  have habv : (a : ℝ)*b*v ≤ Z := calc
    _ ≤ Z ^ (1/10 : ℝ) * Z ^ (7/10 : ℝ) := by gcongr
    _ = Z ^ (4/5 : ℝ) := by rw [← rpow_add hp]; norm_num
    _ ≤ _ := by simpa using rpow_le_rpow_of_exponent_le h₁ (by norm_num : (4/5 : ℝ) ≤ 1)
  have huv : Z < (u : ℝ)*v := calc
    _ = Z ^ (1 : ℝ) := (rpow_one _).symm
    _ ≤ Z ^ (6/5 : ℝ) := rpow_le_rpow_of_exponent_le h₁ (by norm_num)
    _ = Z ^ (3/5 : ℝ) * Z ^ (3/5 : ℝ) := by rw [← rpow_add hp]; norm_num
    _ < _ := mul_lt_mul'' hu hv (by positivity) (by positivity)
  have huv' : (u : ℝ)*v ≤ Z ^ (7/5 : ℝ) := calc
    _ ≤ Z ^ (7/10 : ℝ) * Z ^ (7/10 : ℝ) := by gcongr
    _ = _ := by rw [← rpow_add hp]; norm_num
  have htotal : ((a : ℝ)*b)*((u : ℝ)*v) ≤ (z : ℝ)^2 := calc
    _ ≤ Z ^ (1/10 : ℝ) * Z ^ (7/5 : ℝ) := by gcongr
    _ = Z ^ (3/2 : ℝ) := by rw [← rpow_add hp]; norm_num
    _ ≤ Z ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le h₁ (by norm_num)
    _ = _ := by simp [Z]
  dsimp only [Z] at habv huv
  exact ⟨by exact_mod_cast habu, by exact_mod_cast habv, by exact_mod_cast huv,
    by unfold block; exact_mod_cast htotal⟩

/-- The asserted (J^2/L) lower bound at (x=z^4), for the same cutoffs
as the first endpoint. -/
theorem secondEndpoint_lower :
    ∀ᶠ z : ℕ in atTop,
      (log (7/6) / 2)^2 * J z^2 / (1024 * L z) ≤ normalizedCount 4 z := by
  let K := log (7/6) / 2
  have hK : 0 < K := div_pos (log_pos (by norm_num)) (by norm_num)
  obtain ⟨X₀,hSupply⟩ := eventually_atTop.mp dyadic_primeSupply
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := tendsto_log_atTop.comp (tendsto_log_atTop.comp hcast)
  have hmedium := hcast.eventually primeMass_medium_eventually
  have hsmall := hcast.eventually primeMass_small_eventually
  have hmedcap := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/5)).comp hcast).eventually
    (eventually_ge_atTop (2/K))
  have hzlarge := hcast.eventually (eventually_ge_atTop (max 4 X₀))
  filter_upwards [hmedium,hsmall,hmedcap,hzlarge,hJ.eventually (eventually_ge_atTop 4)] with
    z hmedium hsmall hmedcap hzlarge hj
  have hz4 : (4 : ℝ) ≤ z := (le_max_left _ _).trans hzlarge
  have hz : (1 : ℝ) < z := by linarith
  have hz0 : (0 : ℝ) < z := by linarith
  have hl := log_pos hz
  let A := (z : ℝ) ^ (J z ^ 30)⁻¹
  let S := intervalPrimes (cutoff z) A
  let M := intervalPrimes ((z : ℝ) ^ (3/5 : ℝ)) ((z : ℝ) ^ (7/10 : ℝ))
  have hSA : J z / 2 ≤ ∑ p ∈ S, (1 : ℝ)/p := by
    change J z / 2 ≤ primeMass (J z ^ 100) A at hsmall
    simpa [S, primeMass, intervalPrimes, cutoff] using hsmall
  have hMA : K ≤ ∑ p ∈ M, (1 : ℝ)/p := hmedium
  have hy : 1 ≤ cutoff z := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    exact one_le_pow₀ (by linarith)
  have hSmem (p) (hp : p ∈ S) := (mem_intervalPrimes (by positivity)).mp hp
  have hMmem (p) (hp : p ∈ M) := (mem_intervalPrimes (by positivity)).mp hp
  have hSP := pairMass_ge (by linarith : 0 ≤ J z/2) hSA (fun p hp => by
    have hpp : (1 : ℝ) ≤ p := by exact_mod_cast (hSmem p hp).1.pos
    calc
      (1 : ℝ)/p ≤ (1 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by simpa using hpp)
      _ ≤ _ := by linarith)
  have hMP := pairMass_ge hK.le hMA (fun p hp => by
    have hpp := (hMmem p hp).2.1
    have hcap : 2 / K ≤ p := le_trans hmedcap hpp.le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hMmem p hp).1.pos
    have h := (div_le_iff₀ hK).mp hcap
    exact (div_le_iff₀ hp0).mpr (by linarith))
  have hA : A ≤ (z : ℝ) ^ (1/20 : ℝ) := by
    apply rpow_le_rpow_of_exponent_le hz.le
    have hh : (4 : ℝ)^30 ≤ J z ^ 30 := by gcongr
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    norm_num at hh
    linarith
  have hCount := secondEndpoint_weighted_lower (x := z^4) (y := cutoff z) (z := z)
    hSupply hy (fun p hp => (hSmem p hp).1) (fun p hp => (hMmem p hp).1) (S := S) (M := M)
    (by
      rintro ⟨a,b⟩ hab ⟨u,v⟩ huv
      obtain ⟨ha,hb,_⟩ := mem_increasingPairs.mp hab
      obtain ⟨hu,hv,_⟩ := mem_increasingPairs.mp huv
      obtain ⟨habu,habv,hzuv,htotal⟩ := secondEndpoint_geometry hz
        ((hSmem a ha).2.2.trans hA) ((hSmem b hb).2.2.trans hA)
        (hMmem u hu).2.1 (hMmem v hv).2.1 (hMmem u hu).2.2 (hMmem v hv).2.2
      have hm0 : 0 < block (a,b) (u,v) :=
        Nat.mul_pos (Nat.mul_pos (hSmem a ha).1.pos (hSmem b hb).1.pos)
          (Nat.mul_pos (hMmem u hu).1.pos (hMmem v hv).1.pos)
      have hm0' : (0 : ℝ) < (block (a,b) (u,v) : ℝ) := by exact_mod_cast hm0
      have htot : (block (a,b) (u,v) : ℝ) ≤ (z : ℝ)^2 := by exact_mod_cast htotal
      have hspace : (z : ℝ)^2 ≤ ((z^4 : ℕ) : ℝ) / (block (a,b) (u,v) : ℝ) := by
        rw [le_div_iff₀ hm0', Nat.cast_pow]
        calc
          _ ≤ (z : ℝ)^2 * (z : ℝ)^2 := mul_le_mul_of_nonneg_left htot (by positivity)
          _ = _ := by ring
      have hz2 : (2 : ℝ) * z < (z : ℝ)^2 := by nlinarith
      exact ⟨by exact_mod_cast (hSmem a ha).2.1, habu, habv, hzuv, by linarith,
        ((le_max_right _ _).trans hzlarge).trans (by linarith)⟩)
  have hmass := mul_le_mul hSP hMP (by positivity) ((by positivity : 0 ≤ (J z/2)^2/4).trans hSP)
  have hprod := (mul_le_mul_of_nonneg_left hmass
    (show (0 : ℝ) ≤ ((z^4 : ℕ) : ℝ) / (4 * log (z^4 : ℕ)) by
      rw [Nat.cast_pow, log_pow]; positivity)).trans hCount
  rw [Nat.cast_pow, log_pow] at hprod
  unfold normalizedCount L
  apply (le_div_iff₀ (by positivity)).mpr
  change K^2 * J z^2 / (1024 * log z) * (z : ℝ)^4 ≤ _
  convert hprod using 1
  norm_num
  ring

#print axioms secondEndpoint_lower
end KiwiLean.P11a
