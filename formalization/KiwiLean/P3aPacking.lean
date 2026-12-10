module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Difference packing for the mixed-radix digit sets in P3a. -/

@[expose] public section
namespace KiwiLean.P3a

open Finset

/-- A finite symmetric forbidden set with a small enough cardinality allows a greedy packing. -/
theorem exists_difference_packing {G : Type*} [Fintype G] [AddCommGroup G]
    {D : Finset G} (hzero : 0 ∈ D) (hneg : ∀ x ∈ D, -x ∈ D) {m : ℕ}
    (hsize : m * D.card < Fintype.card G) :
    ∃ s : Finset G, s.card = m ∧ (s : Set G).Pairwise (fun x y => x-y ∉ D) := by
  classical
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨s, hcard, hp⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ m)).trans_lt hsize)
    let bad := s.biUnion fun x => D.image (x + ·)
    have hbad : bad.card ≤ m * D.card := by
      rw [← hcard]
      exact card_biUnion_le_card_mul s _ _ (fun _ _ => card_image_le)
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card
      (s := bad) (t := (univ : Finset G)) (by
        rw [card_univ]
        exact hbad.trans_lt ((Nat.mul_le_mul_right _ (Nat.le_succ m)).trans_lt hsize))
    have havoid (y : G) (hy : y ∈ s) : x-y ∉ D := by
      intro hd
      apply hx
      exact mem_biUnion.mpr ⟨y, hy, mem_image.mpr ⟨x-y, hd, by rw [add_comm, sub_add_cancel]⟩⟩
    have hxs : x ∉ s := fun h => (havoid x h) (by simpa using hzero)
    refine ⟨insert x s, by rw [card_insert_of_notMem hxs, hcard], ?_⟩
    intro a ha b hb hab
    change a ∈ insert x s at ha
    change b ∈ insert x s at hb
    rcases mem_insert.mp ha with hax | has
    · subst a
      exact havoid b ((mem_insert.mp hb).resolve_left hab.symm)
    · rcases mem_insert.mp hb with hbx | hbs
      · subst b
        intro hd
        exact havoid a has (by simpa only [neg_sub] using hneg _ hd)
      · exact hp has hbs hab

/-- Representable differences modulo (M) form a finite symmetric set. -/
noncomputable def residueDifferences (M : ℕ) [NeZero M] (A : Set ℕ) : Finset (ZMod M) :=
  open Classical in univ.filter fun x => ∃ a ∈ A, ∃ b ∈ A, (a : ZMod M) - (b : ZMod M) = x

theorem mem_residueDifferences {M : ℕ} [NeZero M] {A : Set ℕ} {x : ZMod M} :
    x ∈ residueDifferences M A ↔
      ∃ a ∈ A, ∃ b ∈ A, (a : ZMod M) - (b : ZMod M) = x := by
  simp [residueDifferences]

/-- Lift a packing of difference residues to disjoint nonnegative translates. -/
theorem exists_disjoint_translates_of_modulus {M : ℕ} [NeZero M] {A : Set ℕ}
    (hA : A.Nonempty) {m : ℕ} (hsize : m * (residueDifferences M A).card < M) :
    ∃ s : Fin m → ℕ,
      Pairwise (fun i j => Disjoint ((fun a => a + s i) '' A) ((fun a => a + s j) '' A)) := by
  let D := residueDifferences M A
  obtain ⟨a, ha⟩ := hA
  have hz : (0 : ZMod M) ∈ D := mem_residueDifferences.mpr ⟨a, ha, a, ha, sub_self _⟩
  have hs (x : ZMod M) (hx : x ∈ D) : -x ∈ D := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_residueDifferences.mp hx
    exact mem_residueDifferences.mpr ⟨b, hb, a, ha, by rw [neg_sub]⟩
  obtain ⟨S, hS, hpack⟩ := exists_difference_packing hz hs (by rwa [ZMod.card])
  let e := S.equivFinOfCardEq hS
  let f (i : Fin m) : ZMod M := e.symm i
  refine ⟨fun i => (f i).val, fun i j hij => Set.disjoint_left.mpr ?_⟩
  rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
  have hab : a + (f i).val = b + (f j).val := hax.trans hbx.symm
  have he : (a : ZMod M) + f i = (b : ZMod M) + f j := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using congrArg (fun z : ℕ => (z : ZMod M)) hab
  have hne : f i ≠ f j := fun h => hij (e.symm.injective (Subtype.ext h))
  apply hpack (e.symm i).property (e.symm j).property hne
  exact mem_residueDifferences.mpr ⟨b, hb, a, ha, by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using he.symm⟩

/-- Active digit positions in the first (N) columns. -/
noncomputable def activePositions (T : Set ℕ) (N : ℕ) : Finset ℕ :=
  open Classical in (range N).filter (· ∈ T)

theorem mem_activePositions {T : Set ℕ} {N j : ℕ} :
    j ∈ activePositions T N ↔ j < N ∧ j ∈ T := by
  simp [activePositions]

private theorem active_block_bound {T : Set ℕ} (c e : ℕ)
    (hno : ∀ j, c ≤ j → ¬ (j ∈ T ∧ j+e ∈ T)) :
    (open Classical in (Ico c (c+2*e)).filter (· ∈ T)).card ≤ e := by
  classical
  let X := (Ico c (c+2*e)).filter (· ∈ T)
  let f (j : ℕ) := if j < c+e then j-c else j-(c+e)
  have hX : X.card ≤ (range e).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      obtain ⟨⟨hlo, hhi⟩, _⟩ := mem_filter.mp (show j ∈ X from hj) |>.imp_left mem_Ico.mp
      change f j ∈ range e
      rw [mem_range]
      simp only [f]
      split <;> omega
    · intro x hx y hy he
      obtain ⟨⟨hxl, hxh⟩, hxT⟩ := mem_filter.mp (show x ∈ X from hx) |>.imp_left mem_Ico.mp
      obtain ⟨⟨hyl, hyh⟩, hyT⟩ := mem_filter.mp (show y ∈ X from hy) |>.imp_left mem_Ico.mp
      change f x = f y at he
      simp only [f] at he
      split at he <;> split at he
      · omega
      · have h : x+e = y := by omega
        exact (hno x hxl ⟨hxT, h ▸ hyT⟩).elim
      · have h : y+e = x := by omega
        exact (hno y hyl ⟨hyT, h ▸ hxT⟩).elim
      · omega
  simpa only [card_range] using hX

/-- If positions (e) apart cannot both be active after (L), at most half of each
subsequent block of length (2e) is active. -/
theorem active_prefix_bound {T : Set ℕ} (L e k : ℕ)
    (hno : ∀ j, L ≤ j → ¬ (j ∈ T ∧ j+e ∈ T)) :
    (activePositions T (L+2*e*k)).card ≤ L+e*k := by
  classical
  induction k with
  | zero => simpa [activePositions] using
      (card_filter_le (s := range L) (p := (· ∈ T)))
  | succ k ih =>
    let c := L+2*e*k
    have hc : L ≤ c := by dsimp [c]; omega
    have hlen : L+2*e*(k+1) = c+2*e := by dsimp [c]; ring
    rw [hlen]
    have hsplit : activePositions T (c+2*e) =
        activePositions T c ∪ ((Ico c (c+2*e)).filter (· ∈ T)) := by
      ext j
      simp only [mem_union, mem_activePositions, mem_filter, mem_Ico]
      constructor
      · rintro ⟨hj, hT⟩
        by_cases hcj : j < c
        · exact Or.inl ⟨hcj, hT⟩
        · exact Or.inr ⟨⟨by omega, hj⟩, hT⟩
      · rintro (⟨hj,hT⟩ | ⟨⟨_,hj⟩,hT⟩)
        · refine ⟨lt_of_lt_of_le hj ?_, hT⟩
          exact Nat.le_add_right _ _
        · exact ⟨hj,hT⟩
    rw [hsplit]
    have hblock := active_block_bound c e fun j hj => hno j (hc.trans hj)
    calc
      _ ≤ (activePositions T c).card + ((Ico c (c+2*e)).filter (· ∈ T)).card :=
        card_union_le _ _
      _ ≤ (L+e*k)+e := Nat.add_le_add ih hblock
      _ = _ := by ring

#print axioms exists_difference_packing
#print axioms exists_disjoint_translates_of_modulus
#print axioms active_prefix_bound

section Digits

variable {ι : Type*} [Fintype ι]

/-- A finite positional expansion using only the selected mixed-radix slots. -/
def HasSparseDigits (b : ℕ) (q g : ι → ℕ) (T : ι → Set ℕ) (a : ℕ) : Prop :=
  ∃ (f : ι → ℕ → ℕ) (n : ℕ),
    (∀ i j, f i j < q i ∧ (j ∉ T i → f i j = 0)) ∧
    a = ∑ j ∈ range n, ∑ i, f i j * g i * b^j

private theorem base_pow_vanishes (b N j : ℕ) (hj : N ≤ j) :
    (b : ZMod (b^N))^j = 0 := by
  have hz : (b : ZMod (b^N)) ^ N = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [← Nat.sub_add_cancel hj, pow_add, hz, mul_zero]

private noncomputable def residueDigitValue (b N : ℕ) (g : ι → ℕ) (T : ι → Set ℕ)
    (f : ι → ℕ → ℕ) : ZMod (b^N) :=
  ∑ i, ∑ j ∈ activePositions (T i) N, (f i j : ZMod (b^N)) * g i * (b : ZMod (b^N))^j

private theorem exists_residueDigitValue {b N a : ℕ} {q g : ι → ℕ} {T : ι → Set ℕ}
    (ha : HasSparseDigits b q g T a) :
    ∃ f : ι → ℕ → ℕ, (∀ i j, f i j < q i) ∧ (a : ZMod (b^N)) = residueDigitValue b N g T f := by
  classical
  obtain ⟨f, n, hdigits, rfl⟩ := ha
  let f' (i : ι) (j : ℕ) := if j < n then f i j else 0
  have hq (i : ι) : 0 < q i := Nat.zero_lt_of_lt (hdigits i 0).1
  have hf (i : ι) (j : ℕ) : f' i j < q i := by
    by_cases hj : j < n <;> simp [f', hj, (hdigits i j).1, hq i]
  refine ⟨f', hf, ?_⟩
  let term (j : ℕ) : ZMod (b^N) := ∑ i, (f' i j : ZMod (b^N))*g i*(b : ZMod (b^N))^j
  have hval : residueDigitValue b N g T f' = ∑ j ∈ range N, term j := by
    unfold residueDigitValue
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [activePositions, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ T i
    · simp [hj]
    · simp [f', hj, (hdigits i j).2 hj]
  have hin : ∀ j ∈ range n, term j =
      ∑ i, (f i j : ZMod (b^N))*g i*(b : ZMod (b^N))^j := by
    intro j hj
    simp [term, f', mem_range.mp hj]
  rw [hval, Nat.cast_sum]
  push_cast
  rw [← sum_congr rfl hin]
  rcases le_total n N with he | he
  · rw [← sum_range_add_sum_Ico term he]
    have ht : ∑ j ∈ Ico n N, term j = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [term, f', not_lt_of_ge (mem_Ico.mp hj).1]
    rw [ht, add_zero]
  · rw [← sum_range_add_sum_Ico term he]
    have ht : ∑ j ∈ Ico N n, term j = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [term, base_pow_vanishes b N j (mem_Ico.mp hj).1]
    rw [ht, add_zero]

private abbrev DifferenceCode (q : ι → ℕ) (T : ι → Set ℕ) (N : ℕ) :=
  (i : ι) → activePositions (T i) N → Fin (2*q i-1)

private noncomputable def decodeDifference (b N : ℕ) (q g : ι → ℕ) (T : ι → Set ℕ)
    (u : DifferenceCode q T N) : ZMod (b^N) :=
  ∑ i, ∑ j : activePositions (T i) N,
    (((u i j).val : ℤ) - ((q i : ℤ)-1) : ℤ) * g i * (b : ZMod (b^N))^j.val

/-- Each active digit contributes only (2q−1) possible signed differences. -/
theorem residueDifferences_card_le {b N : ℕ} [NeZero (b^N)]
    {q g : ι → ℕ} {T : ι → Set ℕ} {A : Set ℕ}
    (hA : ∀ a ∈ A, HasSparseDigits b q g T a) :
    (residueDifferences (b^N) A).card ≤ ∏ i, (2*q i-1)^((activePositions (T i) N).card) := by
  classical
  let D := (univ : Finset (DifferenceCode q T N)).image (decodeDifference b N q g T)
  have hsub : residueDifferences (b^N) A ⊆ D := by
    intro x hx
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_residueDifferences.mp hx
    obtain ⟨fa, hfa, ha'⟩ := exists_residueDigitValue (N := N) (hA a ha)
    obtain ⟨fc, hfc, hc'⟩ := exists_residueDigitValue (N := N) (hA c hc)
    let z (i : ι) (j : activePositions (T i) N) : ℤ :=
      (fa i j.val : ℤ) - (fc i j.val : ℤ) + (q i : ℤ) - 1
    have hz (i : ι) (j : activePositions (T i) N) :
        0 ≤ z i j ∧ z i j < (2*q i-1 : ℕ) := by
      have ha'' := hfa i j.val
      have hc'' := hfc i j.val
      dsimp [z]
      omega
    let u : DifferenceCode q T N := fun i j => ⟨(z i j).toNat, by
      have h := (hz i j).2
      have he := Int.toNat_of_nonneg (hz i j).1
      omega⟩
    refine mem_image.mpr ⟨u, mem_univ _, ?_⟩
    rw [ha', hc']
    simp only [decodeDifference, residueDigitValue, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_attach (activePositions (T i) N), ← univ_eq_attach]
    apply sum_congr rfl
    intro j _
    have hu : (↑(u i j).val : ℤ) = z i j := Int.toNat_of_nonneg (hz i j).1
    rw [hu]
    unfold z
    push_cast
    ring
  calc
    _ ≤ D.card := card_le_card hsub
    _ ≤ Fintype.card (DifferenceCode q T N) := card_image_le.trans_eq card_univ
    _ = _ := by simp [DifferenceCode, Fintype.card_pi]

end Digits

#print axioms residueDifferences_card_le

private theorem exists_scaled_power_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) (C : ℕ) :
    ∃ k : ℕ, C*a^k < b^k := by
  have hb : a+1 ≤ b := by omega
  have haux (k : ℕ) : (a+k)*a^k ≤ a*b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (a+(k+1))*a ≤ (a+k)*b := by
        apply le_trans _ (Nat.mul_le_mul_left (a+k) hb)
        nlinarith
      calc
        (a+(k+1))*a^(k+1) = ((a+(k+1))*a)*a^k := by rw [pow_succ]; ring
        _ ≤ ((a+k)*b)*a^k := Nat.mul_le_mul_right _ hstep
        _ = ((a+k)*a^k)*b := by ring
        _ ≤ (a*b^k)*b := Nat.mul_le_mul_right _ ih
        _ = a*b^(k+1) := by rw [pow_succ, mul_assoc]
  let k := a*C+1
  refine ⟨k, Nat.lt_of_mul_lt_mul_left (a := a) ?_⟩
  calc
    a * (C*a^k) = (a*C)*a^k := by rw [mul_assoc]
    _ < (a+k)*a^k := Nat.mul_lt_mul_of_pos_right (by dsimp [k]; omega) (pow_pos ha _)
    _ ≤ a*b^k := haux k

section Packing

variable {ι : Type*} [Fintype ι]

/-- Pairing positions e apart in successive blocks guarantees enough difference
residues are absent to pack any finite number of translates. -/
theorem exists_disjoint_sparse_digit_translates {b e L : ℕ} {q g : ι → ℕ}
    {T : ι → Set ℕ} {A : Set ℕ} (hb : 2 ≤ b) (hprod : b = ∏ i, q i)
    (hq : ∀ i, 2 ≤ q i) (he : 0 < e)
    (hno : ∀ i j, L ≤ j → ¬ (j ∈ T i ∧ j+e ∈ T i))
    (hA : A.Nonempty) (hdigits : ∀ a ∈ A, HasSparseDigits b q g T a) (m : ℕ) :
    ∃ s : Fin m → ℕ,
      Pairwise (fun i j => Disjoint ((fun a => a + s i) '' A) ((fun a => a + s j) '' A)) := by
  classical
  let r (i : ι) := 2*q i-1
  let R := ∏ i, r i
  have hr (i : ι) : 0 < r i := by
    have hi := hq i
    dsimp [r]
    omega
  have hR : 0 < R := Finset.prod_pos (fun i _ => hr i)
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, prod_empty] at hprod
    omega
  have hRlt : R < b^2 := by
    rw [hprod, ← prod_pow]
    apply prod_lt_prod_of_nonempty₀ (fun i _ => hr i) _ hne
    intro i _
    have hi := hq i
    dsimp [r]
    have hr' : 2*q i-1+1 = 2*q i := by omega
    nlinarith
  obtain ⟨k,hk⟩ := exists_scaled_power_lt (a := R^e) (b := (b^2)^e)
    (pow_pos hR _) (Nat.pow_lt_pow_left hRlt he.ne') (m*R^L)
  let N := L+2*e*k
  let : NeZero (b^N) := ⟨pow_ne_zero _ (by omega)⟩
  apply exists_disjoint_translates_of_modulus (M := b^N) hA
  calc
    m * (residueDifferences (b^N) A).card ≤
        m * ∏ i, (r i)^((activePositions (T i) N).card) :=
      Nat.mul_le_mul_left _ (residueDifferences_card_le hdigits)
    _ ≤ m * ∏ i, (r i)^(L+e*k) := by
      apply Nat.mul_le_mul_left
      apply prod_le_prod
      intro i _
      exact Nat.pow_le_pow_right (hr i) (active_prefix_bound L e k (hno i))
    _ = (m*R^L) * (R^e)^k := by rw [prod_pow, pow_add, pow_mul]; ring
    _ < ((b^2)^e)^k := hk
    _ ≤ b^L * ((b^2)^e)^k := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    _ = b^N := by unfold N; rw [pow_add, pow_mul, pow_mul]

end Packing

#print axioms exists_disjoint_sparse_digit_translates

end KiwiLean.P3a
