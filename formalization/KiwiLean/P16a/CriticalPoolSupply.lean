module

public import KiwiLean.P16a.PrimesGrowth
public import KiwiLean.P16a.Pool

/-! Disjoint prime sets with logarithmic cutoffs in arithmetic progression.
One prime is chosen from each set. This directly counts distinct supports
while controlling the product of their primes. -/

@[expose] public section
namespace KiwiLean.P16a.Critical
open Finset Real
open scoped Nat.Prime

private lemma fresh_primes {P : Finset ℕ} {x μ : ℝ} (hμ : 512 ≤ μ)
    (hx : μ/2 ≤ x) (hx' : x ≤ 2*μ) (hp : (P.card:ℝ) ≤ exp x / (32*μ)) :
    ∃ Q ⊆ Nat.primesLE ⌊exp x⌋₊, Disjoint P Q ∧
      exp x / (64*μ) ≤ Q.card ∧ ((P ∪ Q).card:ℝ) ≤ exp (x+2) / (32*μ) := by
  have hμ' : 0 < μ := by linarith
  have hx₀ : 0 < x := by linarith
  have hsmall : 32*μ ≤ exp x := by
    have hh := pow_div_factorial_le_exp x hx₀.le 2
    norm_num [Nat.factorial] at hh
    nlinarith only [hh, pow_le_pow_left₀ (by positivity) hx 2,
      mul_le_mul_of_nonneg_right hμ hμ'.le]
  have hc := primeCounting_mul_log_lower (by linarith : 8 ≤ exp x)
  rw [log_exp] at hc
  have ht := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at ht
  have hcount : exp x / (16*μ) ≤ (Nat.primesLE ⌊exp x⌋₊).card := by
    rw [Nat.primesLE_card_eq_primeCounting, div_le_iff₀ (by positivity)]
    linarith only [hc, mul_le_mul_of_nonneg_left ht (exp_pos x).le,
      mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℝ) (π ⌊exp x⌋₊))]
  let q := ⌊exp x / (32*μ)⌋₊
  have hq : (q:ℝ) ≤ exp x / (32*μ) := Nat.floor_le (by positivity)
  have he : exp x / (16*μ) = 2 * (exp x / (32*μ)) := by ring
  have hs : P.card + q ≤ (Nat.primesLE ⌊exp x⌋₊).card := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]; linarith only [hp,hq,he,hcount]
  have hdiff : q ≤ (Nat.primesLE ⌊exp x⌋₊ \ P).card :=
    le_trans (by omega : q ≤ (Nat.primesLE ⌊exp x⌋₊).card - P.card) (le_card_sdiff _ _)
  obtain ⟨Q,hQ,hcQ⟩ := exists_subset_card_eq hdiff
  have hd : Disjoint P Q := disjoint_sdiff.mono_right hQ
  refine ⟨Q,hQ.trans sdiff_subset,hd,?_,?_⟩
  · have hq₁ : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr
      (Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hsmall))
    have hq₂ : exp x / (32*μ) < q+1 := Nat.lt_floor_add_one _
    rw [hcQ,show exp x / (64*μ) = (exp x / (32*μ))/2 by ring]
    linarith only [hq₁,hq₂]
  rw [card_union_of_disjoint hd,hcQ,Nat.cast_add,exp_add]
  refine (add_le_add hp hq).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos x).le,exp_pos x])
    (by positivity)

private lemma extend_injective {P Q : Finset ℕ} {X : Finset (Finset ℕ)}
    (hX : ∀ A ∈ X, A ⊆ P) (hd : Disjoint P Q) :
    Set.InjOn (fun a : Finset ℕ × ℕ => insert a.2 a.1) ↑(X ×ˢ Q) := by
  rintro ⟨A,p⟩ ha ⟨B,q⟩ hb h
  obtain ⟨hA,hp⟩ := mem_product.mp ha
  obtain ⟨hB,hq⟩ := mem_product.mp hb
  change insert p A = insert q B at h
  have hpb : p ∉ B := fun h' => disjoint_left.mp hd (hX B hB h') hp
  have hpa : p ∉ A := fun h' => disjoint_left.mp hd (hX A hA h') hp
  have hpq : p = q := (mem_insert.mp (h ▸ mem_insert_self p A : p ∈ insert q B)).resolve_right hpb
  subst q
  have he := congrArg (fun T => T.erase p) h
  simp only [erase_insert hpa,erase_insert hpb] at he
  rw [he]

/-- At step j the next cutoff is exp(μ + 2j + 1 - r). Their logarithms
sum to rμ. Each prime set is selected outside all earlier sets, whose total
size is bounded by the geometric increase in cutoffs. -/
theorem pool_supply_sharp {n r : ℕ} {μ : ℝ} (hn : 0 < n) (hr : 2 ≤ r)
    (hμ : 512 ≤ μ) (hrμ : 2*(r:ℝ) ≤ μ) (hL : (r:ℝ)*μ ≤ log n) :
    ∃ (P : Finset ℕ) (X : Finset (Finset ℕ)), P ⊆ Nat.primesLE n ∧
      (P.card:ℝ) ≤ exp (μ+r+1) / (32*μ) ∧ X ⊆ P.powersetCard r ∧
      (∀ A ∈ X, (∏ p ∈ A, p) ≤ n) ∧ exp ((r:ℝ)*μ) / (64*μ)^r ≤ X.card := by
  let x (j : ℕ) := μ + 2*(j:ℝ) + 1 - r
  let y (j : ℕ) := (j:ℝ)*(μ+j-r)
  have hμ' : 0 < μ := by linarith
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have aux (j : ℕ) (hj : j ≤ r) :
      ∃ (P : Finset ℕ) (X : Finset (Finset ℕ)), P ⊆ Nat.primesLE n ∧
        (P.card:ℝ) ≤ exp (x j) / (32*μ) ∧ X ⊆ P.powersetCard j ∧
        (∀ A ∈ X, ((∏ p ∈ A, p : ℕ):ℝ) ≤ exp (y j)) ∧
        exp (y j) / (64*μ)^j ≤ X.card := by
    induction j with
    | zero =>
      refine ⟨∅,{∅},empty_subset _,by simp; positivity,?_,?_,?_⟩ <;> simp [y]
    | succ j ih =>
      obtain ⟨P,X,hP,hp,hX,hprod,hc⟩ := ih (by omega)
      have hj' : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
      have hx : μ/2 ≤ x j := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hx' : x j ≤ 2*μ := by unfold x; linarith
      have hxn : ⌊exp (x j)⌋₊ ≤ n := by
        apply (Nat.cast_le (α := ℝ)).mp
        apply (Nat.floor_le (exp_pos _).le).trans
        apply (le_log_iff_exp_le (by positivity)).mp
        linarith only [hx',mul_le_mul_of_nonneg_right hr' hμ'.le,hL]
      obtain ⟨Q,hQ,hd,hq,hpq⟩ := fresh_primes hμ hx hx' hp
      have hsub (A) (h : A ∈ X) := (mem_powersetCard.mp (hX h)).1
      have hab (A) (h : A ∈ X) (p) (hp : p ∈ Q) : p ∉ A :=
        fun hp' => disjoint_left.mp hd (hsub A h hp') hp
      have hy : y (j+1) = y j + x j := by unfold x y; push_cast; ring
      refine ⟨P ∪ Q, (X ×ˢ Q).image (fun a => insert a.2 a.1),
        union_subset hP (hQ.trans (Nat.primesLE_mono hxn)),?_,?_,?_,?_⟩
      · rw [show x (j+1) = x j + 2 by unfold x; push_cast; ring]
        exact hpq
      · intro B hB
        obtain ⟨⟨A,p⟩,h,rfl⟩ := mem_image.mp hB
        obtain ⟨hA,hp⟩ := mem_product.mp h
        exact mem_powersetCard.mpr ⟨insert_subset (mem_union_right _ hp)
          ((hsub A hA).trans subset_union_left),
          (card_insert_of_notMem (hab A hA p hp)).trans
            (congrArg Nat.succ (mem_powersetCard.mp (hX hA)).2)⟩
      · intro B hB
        obtain ⟨⟨A,p⟩,h,rfl⟩ := mem_image.mp hB
        obtain ⟨hA,hp⟩ := mem_product.mp h
        dsimp only
        rw [prod_insert (hab A hA p hp), Nat.cast_mul, hy, exp_add,mul_comm (p:ℝ)]
        exact mul_le_mul (hprod A hA)
          ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE (hQ hp))).trans (Nat.floor_le (exp_pos _).le))
          (by positivity) (exp_pos _).le
      rw [card_image_iff.mpr (extend_injective hsub hd),card_product,Nat.cast_mul,
        hy, exp_add,pow_succ,← div_mul_div_comm]
      exact mul_le_mul hc hq (by positivity) (by positivity)
  obtain ⟨P,X,hP,hp,hX,hprod,hc⟩ := aux r le_rfl
  rw [show y r = (r:ℝ)*μ by unfold y; ring] at hc hprod
  refine ⟨P,X,hP,?_,hX,?_,hc⟩
  · rw [show x r = μ+r+1 by unfold x; ring] at hp
    exact hp
  intro A hA
  exact (Nat.cast_le (α := ℝ)).mp
    ((hprod A hA).trans ((le_log_iff_exp_le (by positivity)).mp hL))

/-- A simpler estimate obtained by dropping the denominator in the pool bound. -/
theorem pool_supply {n r : ℕ} {μ : ℝ} (hn : 0 < n) (hr : 2 ≤ r)
    (hμ : 512 ≤ μ) (hrμ : 2*(r:ℝ) ≤ μ) (hL : (r:ℝ)*μ ≤ log n) :
    ∃ (P : Finset ℕ) (X : Finset (Finset ℕ)), P ⊆ Nat.primesLE n ∧
      (P.card:ℝ) ≤ exp (μ+r+1) ∧ X ⊆ P.powersetCard r ∧
      (∀ A ∈ X, (∏ p ∈ A, p) ≤ n) ∧ exp ((r:ℝ)*μ) / (64*μ)^r ≤ X.card := by
  obtain ⟨P,X,hP,hp,hX,hprod,hc⟩ := pool_supply_sharp hn hr hμ hrμ hL
  exact ⟨P,X,hP,hp.trans (div_le_self (exp_pos _).le (by linarith)),hX,hprod,hc⟩

end KiwiLean.P16a.Critical
