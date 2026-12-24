import Mathlib.NumberTheory.Divisors

/-! Exact interval divisor counts for both endpoint families in P11a. -/

namespace KiwiLean.P11a

/-- The divisors of `n` in the half-open interval `(y, z]`. -/
def intervalDivisors (n y z : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => y < d ∧ d ≤ z)

theorem intervalDivisors_leadingPrimePow
    {a b P k y z : ℕ} (ha : a.Prime) (hb : b.Prime) (hP : P.Prime)
    (hy : a ^ k ≤ y) (hyb : y < b) (hbz : a ^ k * b ≤ z) (hzP : z < P) :
    intervalDivisors (a ^ k * b * P) y z =
      (Finset.range (k + 1)).map
        ⟨fun j => a ^ j * b, fun _ _ h =>
          Nat.pow_right_injective ha.two_le (Nat.mul_right_cancel hb.pos h)⟩ := by
  ext d
  simp only [intervalDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_map,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hd, _⟩, hyd, hdz⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime hP).mp hv with rfl | rfl
    · simp only [mul_one] at hyd hdz ⊢
      obtain ⟨r, s, hr, hs, rfl⟩ := Nat.dvd_mul.mp hu
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow ha).mp hr
      rcases (Nat.dvd_prime hb).mp hs with rfl | rfl
      · have : a ^ j ≤ a ^ k := Nat.le_of_dvd (pow_pos ha.pos _) (Nat.pow_dvd_pow a hj)
        simp only [mul_one] at hyd
        omega
      · exact ⟨j, by omega, rfl⟩
    · have hpos : 0 < u := Nat.pos_of_ne_zero (fun he => by simp [he] at hyd)
      have := Nat.le_of_dvd (Nat.mul_pos hpos hP.pos) (Nat.dvd_mul_left v u)
      omega
  · rintro ⟨j, hj, rfl⟩
    have hjk : j ≤ k := by omega
    have hpow : a ^ j ∣ a ^ k := Nat.pow_dvd_pow a hjk
    have hpl := Nat.le_of_dvd (pow_pos ha.pos k) hpow
    refine ⟨⟨(Nat.mul_dvd_mul_right hpow b).trans (Nat.dvd_mul_right _ _),
      ne_of_gt (Nat.mul_pos (Nat.mul_pos (pow_pos ha.pos _) hb.pos) hP.pos)⟩, ?_, ?_⟩
    · exact lt_of_lt_of_le hyb (Nat.le_of_dvd (Nat.mul_pos (pow_pos ha.pos _) hb.pos)
        (Nat.dvd_mul_left b (a ^ j)))
    · exact (Nat.mul_le_mul_right b hpl).trans hbz

/-- The first endpoint construction has exactly eleven divisors in `(y,z]`. -/
theorem firstEndpoint_eleven
    {b P y z : ℕ} (hb : b.Prime) (hP : P.Prime)
    (hy : 2 ^ 10 ≤ y) (hyb : y < b) (hbz : 2 ^ 10 * b ≤ z) (hzP : z < P) :
    (intervalDivisors (2 ^ 10 * b * P) y z).card = 11 := by
  rw [intervalDivisors_leadingPrimePow Nat.prime_two hb hP hy hyb hbz hzP,
    Finset.card_map, Finset.card_range]

private theorem dvd_two_primes {d a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    d ∣ a * b ↔ d ∈ ({1, a, b, a * b} : Finset ℕ) := by
  constructor
  · intro hd
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime ha).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hb).mp hy with rfl | rfl <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact one_dvd _
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left _ _
    · exact dvd_refl _

private theorem layer_dvd_iff {d w l : ℕ}
    (hw : w.Prime) (hd₀ : 0 < d) (hd : d < w)
    (hl : l = 1 ∨ l.Prime) :
    w ∣ d * l ↔ l = w := by
  refine ⟨?_, fun h => h ▸ Nat.dvd_mul_left _ _⟩
  intro h
  rcases hw.dvd_mul.mp h with h | h
  · exact ((not_le_of_gt hd) (Nat.le_of_dvd hd₀ h)).elim
  · rcases hl with rfl | hl
    · exact (hw.ne_one (Nat.dvd_one.mp h)).elim
    · exact ((Nat.dvd_prime hl).mp h).resolve_left hw.ne_one |>.symm

/-- The second endpoint construction has exactly eleven divisors in `(y,z]`. -/
theorem secondEndpoint_eleven
    {a b u v P y z : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hu : u.Prime) (hv : v.Prime) (hP : P.Prime)
    (hab : a < b) (huv : u < v) (hy₁ : 1 ≤ y) (hya : y < a)
    (hsmall : a * b < u) (hbig : a * b * v ≤ z) (hzuv : z < u * v) (hzP : z < P) :
    (intervalDivisors (a * b * (u * v) * P) y z).card = 11 := by
  classical
  let A : Finset ℕ := {1, a, b, a*b}
  let B : Finset ℕ := {1, u, v}
  let S := A ×ˢ B
  let f : ℕ × ℕ → ℕ := fun ij => ij.1 * ij.2
  have ha₁ := ha.one_lt
  have hb₁ := hb.one_lt
  have hu₁ := hu.one_lt
  have hv₁ := hv.one_lt
  have hab₁ : a < a*b := by
    simpa using Nat.mul_lt_mul_of_pos_left hb.one_lt ha.pos
  have hab₂ : b < a*b := by
    simpa using Nat.mul_lt_mul_of_pos_right ha.one_lt hb.pos
  have Apos : ∀ {d}, d ∈ A → 0 < d := fun h =>
    Nat.pos_of_dvd_of_pos ((dvd_two_primes ha hb).mpr h) (Nat.mul_pos ha.pos hb.pos)
  have Ale : ∀ {d}, d ∈ A → d ≤ a*b := fun h =>
    Nat.le_of_dvd (Nat.mul_pos ha.pos hb.pos) ((dvd_two_primes ha hb).mpr h)
  have Bcases : ∀ {l}, l ∈ B → l = 1 ∨ l = u ∨ l = v := by
    intro l hl
    simpa [B] using hl
  have Bpos : ∀ {d}, d ∈ B → 0 < d := by
    intro d hd
    rcases Bcases hd with rfl | rfl | rfl <;> omega
  have inj : Set.InjOn f (↑S : Set (ℕ × ℕ)) := by
    rintro ⟨d,l⟩ h₁ ⟨e,k⟩ h₂ h
    obtain ⟨hd,hl⟩ := Finset.mem_product.mp h₁
    obtain ⟨he,hk⟩ := Finset.mem_product.mp h₂
    change d*l = e*k at h
    have lp : ∀ {l}, l ∈ B → l = 1 ∨ l.Prime := by
      intro l hl
      rcases Bcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hu
      · exact Or.inr hv
    have hu1 := layer_dvd_iff hu (Apos hd) (lt_of_le_of_lt (Ale hd) hsmall) (lp hl)
    have hu2 := layer_dvd_iff hu (Apos he) (lt_of_le_of_lt (Ale he) hsmall) (lp hk)
    have hv1 := layer_dvd_iff hv (Apos hd) (lt_of_le_of_lt (Ale hd) (hsmall.trans huv)) (lp hl)
    have hv2 := layer_dvd_iff hv (Apos he) (lt_of_le_of_lt (Ale he) (hsmall.trans huv)) (lp hk)
    have eu : l = u ↔ k = u := hu1.symm.trans (h ▸ hu2)
    have ev : l = v ↔ k = v := hv1.symm.trans (h ▸ hv2)
    have hh : l = k := by
      rcases Bcases hl with hL | hL | hL <;> rcases Bcases hk with hK | hK | hK <;> omega
    subst k
    exact Prod.ext (Nat.mul_right_cancel (Bpos hl) h) rfl
  have eq : intervalDivisors (a*b*(u*v)*P) y z = (S.image f).erase 1 := by
    ext d
    simp only [intervalDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_erase,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hd,_⟩, hdy, hdz⟩
      obtain ⟨r,t,hr,ht,rfl⟩ := Nat.dvd_mul.mp hd
      rcases (Nat.dvd_prime hP).mp ht with rfl | rfl
      · simp only [mul_one] at hdy hdz ⊢
        obtain ⟨e,l,he,hl,rfl⟩ := Nat.dvd_mul.mp hr
        have ha' := (dvd_two_primes ha hb).mp he
        have hb' : l ∈ B := by
          have hh := (dvd_two_primes hu hv).mp hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl | rfl | rfl
          · simp [B]
          · simp [B]
          · simp [B]
          · exact False.elim (by
              have := Nat.le_of_dvd (by omega : 0 < e*(u*v)) (Nat.dvd_mul_left (u*v) e)
              omega)
        exact ⟨by omega, ⟨(e,l), Finset.mem_product.mpr ⟨ha', hb'⟩, rfl⟩⟩
      · have := Nat.le_of_dvd (by omega : 0 < r*t) (Nat.dvd_mul_left t r)
        omega
    · rintro ⟨hd,⟨⟨e,l⟩,hmem,rfl⟩⟩
      obtain ⟨he,hl⟩ := Finset.mem_product.mp hmem
      change e*l ≠ 1 at hd
      have ed := (dvd_two_primes ha hb).mpr he
      have ld : l ∣ u*v := by
        apply (dvd_two_primes hu hv).mpr
        rcases Bcases hl with rfl | rfl | rfl <;> simp
      have el : l ≤ v := by
        rcases Bcases hl with rfl | rfl | rfl <;> omega
      refine ⟨⟨(Nat.mul_dvd_mul ed ld).trans (Nat.dvd_mul_right _ _),
          ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos)
            (Nat.mul_pos hu.pos hv.pos)) hP.pos)⟩, ?_, ?_⟩
      · change y < e*l
        have h₀ : a ≤ e ∨ u ≤ l := by
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · rcases Bcases hl with hl1 | hl1 | hl1
            · exact (hd ((one_mul _).trans hl1)).elim
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
          · exact Or.inl (le_refl _)
          · exact Or.inl (le_of_lt hab)
          · exact Or.inl (le_of_lt hab₁)
        rcases h₀ with h | h
        · exact lt_of_lt_of_le hya
            (h.trans (Nat.le_of_dvd (Nat.mul_pos (Apos he) (Bpos hl)) (Nat.dvd_mul_right _ _)))
        · exact lt_of_lt_of_le (by omega : y < u)
            (h.trans (Nat.le_of_dvd (Nat.mul_pos (Apos he) (Bpos hl)) (Nat.dvd_mul_left _ _)))
      · exact (Nat.mul_le_mul (Ale he) el).trans hbig
  have mem : 1 ∈ S.image f := Finset.mem_image.mpr
    ⟨(1,1), Finset.mem_product.mpr ⟨by simp [A], by simp [B]⟩, rfl⟩
  have cardA : A.card = 4 := by
    simp [A, Finset.card_insert_of_notMem, show 1 ≠ a by omega, show 1 ≠ b by omega,
      show 1 ≠ a*b by omega, ne_of_lt hab, ne_of_lt hab₁, ne_of_lt hab₂]
  have cardB : B.card = 3 := by
    simp [B, Finset.card_insert_of_notMem, show 1 ≠ u by omega, show 1 ≠ v by omega, ne_of_lt huv]
  rw [eq, Finset.card_erase_of_mem mem, Finset.card_image_of_injOn inj, Finset.card_product, cardA, cardB]

#print axioms firstEndpoint_eleven
#print axioms secondEndpoint_eleven

end KiwiLean.P11a
