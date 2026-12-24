import DivisorEvalGlobal
namespace KiwiLean.P3a
open KiwiP3a
open Polynomial
open scoped BigOperators

variable {K J : Type*} [Field K] [Fintype J]

/-- Points for which the eventual root recursion is used. -/
def IsNontorsionPoint (a : K) : Prop := a ≠ 0 ∧ ∀ n : ℕ, 0 < n → a ^ n ≠ 1

theorem IsNontorsionPoint.of_pow {a : K} {k : ℕ} (hk : 0 < k)
    (h : IsNontorsionPoint (a ^ k)) : IsNontorsionPoint a := by
  refine ⟨fun hz => h.1 (by simp [hz,zero_pow hk.ne']), ?_⟩
  intro n hn he
  apply h.2 n hn
  rw [← pow_mul, mul_comm, pow_mul, he, one_pow]

theorem IsNontorsionPoint.pow {a : K} {k : ℕ} (hk : 0 < k)
    (h : IsNontorsionPoint a) : IsNontorsionPoint (a ^ k) :=
  ⟨pow_ne_zero _ h.1, fun n hn he => h.2 _ (mul_pos hk hn) (by rwa [pow_mul])⟩

/-- Stable natural values give a global nontorsion divisor satisfying the
exact weighted order recurrence at every nontorsion point. -/
theorem exists_nontorsion_divisor [IsAlgClosed K] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (w : J → ℕ) (hw : ∀ i, k < w i) (Q : K[X])
    (h : ∀ a : K, IsNontorsionPoint a →
      ∃ (B v : ℕ), ∀ (r : K → K), (∀ x, (r x)^k = x) → ∀ j ≥ B,
        divisorEval r w (fun z => Q.rootMultiplicity z) m j a = v) :
    ∃ μ : K → ℕ,
      (∀ a, ¬IsNontorsionPoint a → μ a = 0) ∧
      (∀ a, IsNontorsionPoint a →
        ∃ B, ∀ (r : K → K), (∀ x, (r x)^k = x) → ∀ j ≥ B,
          divisorEval r w (fun z => Q.rootMultiplicity z) m j a = μ a) ∧
      (∀ y, IsNontorsionPoint y →
        m * μ (y ^ k) + ∑ i, μ (y ^ w i) = Q.rootMultiplicity y) := by
  classical
  choose B v hv using h
  let μ : K → ℕ := fun a => if ha : IsNontorsionPoint a then v a ha else 0
  have stable (a : K) (ha : IsNontorsionPoint a) :
      ∃ b, ∀ (r : K → K), (∀ x, (r x)^k = x) → ∀ j ≥ b,
        divisorEval r w (fun z => Q.rootMultiplicity z) m j a = μ a := by
    refine ⟨B a ha, ?_⟩
    intro r hr j hj
    simpa only [μ,dite_eq_left ha] using hv a ha r hr j hj
  refine ⟨μ, (by intro a ha; simp [μ,ha]), stable, ?_⟩
  intro y hy
  let a := y ^ k
  have ha : IsNontorsionPoint a := hy.pow hk
  let r : K → K := fun x => if x = a then y else Classical.choose (IsAlgClosed.exists_pow_nat_eq x hk)
  have hra : r a = y := by simp [r]
  have hr (x : K) : r x ^ k = x := by
    by_cases hx : x = a
    · simpa only [r,ite_eq_left hx,a] using hx.symm
    · simpa only [r,ite_eq_right hx] using (Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hk) :
        (Classical.choose (IsAlgClosed.exists_pow_nat_eq x hk)) ^ k = x)
  obtain ⟨b,hb⟩ := stable a ha
  have hwi (i : J) : IsNontorsionPoint (y ^ w i) := hy.pow (hk.trans (hw i))
  choose b' hb' using fun i : J => stable _ (hwi i)
  let d := max b (Finset.univ.sup b')
  have hd : b ≤ d+1 := by exact (le_max_left _ _).trans (Nat.le_succ _)
  have hdi (i : J) : b' i ≤ d :=
    (Finset.le_sup (f:=b') (Finset.mem_univ i)).trans (le_max_right _ _)
  have H := hb r hr (d+1) hd
  rw [divisorEval, hra] at H
  have hh : (∑ i, divisorEval r w (fun z => Q.rootMultiplicity z) m d (y^w i)) =
      ∑ i, (μ (y^w i) : ℚ) := by
    exact Finset.sum_congr rfl fun i _ => hb' i r hr d (hdi i)
  rw [hh] at H
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have e := (div_eq_iff hm').mp H
  have q : (m : ℚ) * μ a + ∑ i, (μ (y^w i) : ℚ) = Q.rootMultiplicity y := by linarith
  exact_mod_cast q

/-- The nonzero divisor support is contained in the k-th powers of the
finitely many polynomial roots. -/
theorem finite_nontorsion_divisor_support [IsAlgClosed K] {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (w : J → ℕ) {Q : K[X]} (hQ : Q ≠ 0)
    (μ : K → ℕ)
    (hzero : ∀ a, ¬IsNontorsionPoint a → μ a = 0)
    (hrec : ∀ y, IsNontorsionPoint y →
      m * μ (y ^ k) + ∑ i, μ (y ^ w i) = Q.rootMultiplicity y) :
    {a | μ a ≠ 0}.Finite := by
  classical
  refine ((Q.roots.toFinset.image (fun z => z ^ k)).finite_toSet).subset ?_
  intro a ha
  have ha0 : μ a ≠ 0 := ha
  have hn : IsNontorsionPoint a := by
    by_contra ht
    exact ha0 (hzero a ht)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq a hk
  have h := hrec y (IsNontorsionPoint.of_pow hk (hy ▸ hn))
  rw [hy] at h
  have hmul := Nat.mul_pos hm (Nat.pos_of_ne_zero ha0)
  have hpos : 0 < Q.rootMultiplicity y := by omega
  have hroot : Q.IsRoot y := by
    by_contra hz
    rw [Polynomial.rootMultiplicity_eq_zero hz] at hpos
    omega
  exact Finset.mem_image.mpr ⟨y, Multiset.mem_toFinset.mpr ((Q.mem_roots hQ).mpr hroot), hy⟩

/-- The canonical nontorsion divisor is invariant under automorphisms
fixing the numerator polynomial. -/
theorem nontorsion_divisor_invariant [IsAlgClosed K] {k m : ℕ} (hk : 0 < k)
    (w : J → ℕ) {Q : K[X]} (μ : K → ℕ)
    (hzero : ∀ a, ¬IsNontorsionPoint a → μ a = 0)
    (hstable : ∀ a, IsNontorsionPoint a →
      ∃ B, ∀ (r : K → K), (∀ x, (r x)^k = x) → ∀ j ≥ B,
        divisorEval r w (fun z => Q.rootMultiplicity z) m j a = μ a)
    (e : K ≃+* K) (hQ : Q.map e.toRingHom = Q) (a : K) :
    μ (e a) = μ a := by
  classical
  have hn : IsNontorsionPoint (e a) ↔ IsNontorsionPoint a := by
    constructor
    · intro h
      refine ⟨fun hz => h.1 (by simp [hz]), ?_⟩
      intro n hn he
      apply h.2 n hn
      simpa only [map_pow, map_one] using congrArg e he
    · intro h
      refine ⟨fun hz => h.1 (e.injective (by simpa only [map_zero] using hz)), ?_⟩
      intro n hn he
      apply h.2 n hn
      apply e.injective
      simpa only [map_pow, map_one] using he
  by_cases ha : IsNontorsionPoint a
  · obtain ⟨d,hd⟩ := hstable a ha
    obtain ⟨b,hb⟩ := hstable (e a) (hn.mpr ha)
    let r : K → K := fun x => Classical.choose (IsAlgClosed.exists_pow_nat_eq x hk)
    have hr (x : K) : (r x)^k = x :=
      Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hk)
    obtain ⟨s,hs,hse⟩ := extend_radical_section e.toRingHom hk r hr
    let j := max d b
    have H := divisorEval_map e.toMonoidHom r s w
      (fun z => (Q.rootMultiplicity z : ℚ)) (fun z => (Q.rootMultiplicity z : ℚ)) m hse
      (by
        intro x
        change (Q.rootMultiplicity (e x) : ℚ) = Q.rootMultiplicity x
        have H := Polynomial.eq_rootMultiplicity_map (p:=Q) (f:=e.toRingHom) e.injective x
        rw [hQ] at H
        exact_mod_cast H.symm
      ) j a
    change divisorEval s w (fun z => Q.rootMultiplicity z) m j (e a) =
      divisorEval r w (fun z => Q.rootMultiplicity z) m j a at H
    rw [hb s hs _ (le_max_right _ _), hd r hr _ (le_max_left _ _)] at H
    exact_mod_cast H
  · rw [hzero a ha, hzero _ (ha ∘ hn.mp)]

#print axioms nontorsion_divisor_invariant
#print axioms finite_nontorsion_divisor_support
#print axioms exists_nontorsion_divisor
end KiwiLean.P3a
