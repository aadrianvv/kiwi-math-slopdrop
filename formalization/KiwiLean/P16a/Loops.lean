module

public import KiwiLean.P16a.Collection
public import KiwiLean.P16a.DirectTerminal
public import KiwiLean.P16a.MiddleGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A connected bicycle can use at most two loops if its excess is one.
In the prime graph, the loops are the integers with one large prime. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle

section Graph

variable {E V : Type} [DecidableEq E] [DecidableEq V] {a b : E → V} {B : Finset E}

private lemma extend_connected_labels {S : Finset E} {e : E}
    (hs : (vertices a b S).card ≤ (S.filter fun x ↦ a x ≠ b x).card + 1)
    (he : e ∉ S) (touch : a e ∈ vertices a b S ∨ b e ∈ vertices a b S) :
    (vertices a b (insert e S)).card ≤ ((insert e S).filter fun x ↦ a x ≠ b x).card + 1 := by
  have heq : vertices a b (insert e S) = insert (a e) (insert (b e) (vertices a b S)) := by
    rw [vertices, image_insert, image_insert, insert_union, union_insert, vertices]
  rw [heq, filter_insert]
  by_cases hab : a e = b e
  · have hb : b e ∈ vertices a b S := by simpa [hab] using touch
    rw [ite_eq_right (not_not.mpr hab), hab, insert_eq_of_mem hb, insert_eq_of_mem hb]
    exact hs
  · rw [ite_eq_left hab, card_insert_of_notMem (fun h ↦ he (mem_filter.mp h).1)]
    rcases touch with h | h
    · rw [insert_comm, insert_eq_of_mem h]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hs)
    · rw [insert_eq_of_mem h]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hs)

/-- Grow an edge family one incident edge at a time. Only a nonloop can
introduce a fresh vertex after the first vertex. -/
theorem IsBicycle.nonloops (h : IsBicycle a b B) :
    (vertices a b B).card ≤ (B.filter fun x ↦ a x ≠ b x).card + 1 := by
  classical
  let good (S : Finset E) :=
    (vertices a b S).card ≤ (S.filter fun x ↦ a x ≠ b x).card + 1
  obtain ⟨e, he⟩ := card_pos.mp (Nat.zero_lt_of_lt h.excess)
  have he' : {e} ∈ B.powerset.filter good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr he), ?_⟩
    by_cases hab : a e = b e
    · simp [good, vertices, hab]
    · simp [good, vertices, hab]
      exact ⟨e, mem_filter.mpr ⟨mem_singleton_self _, hab⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ card ⟨_, he'⟩
  obtain ⟨hSB, hgood⟩ := mem_filter.mp hS
  have hs := mem_powerset.mp hSB
  by_cases hBS : B ⊆ S
  · exact (Subset.antisymm hBS hs).symm ▸ (show good S from hgood)
  have hne : S.Nonempty := card_pos.mp ((card_pos.mpr (singleton_nonempty e)).trans_le (hmax _ he'))
  obtain ⟨v, hv⟩ := h.connected S ⟨hs, hBS⟩ hne
  obtain ⟨hv, hv'⟩ := mem_inter.mp hv
  obtain ⟨f, hf, heq⟩ := (mem_vertices a b).mp hv'
  obtain ⟨hf, hnot⟩ := mem_sdiff.mp hf
  have ht : a f ∈ vertices a b S ∨ b f ∈ vertices a b S := by
    rcases heq with heq | heq
    · exact Or.inl (heq.symm ▸ hv)
    · exact Or.inr (heq.symm ▸ hv)
  have hu := hmax (insert f S) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hf hs), extend_connected_labels hgood hnot ht⟩)
  rw [card_insert_of_notMem hnot] at hu
  omega

theorem MinimalBicycle.loops (h : MinimalBicycle a b B) :
    (B.filter fun x ↦ a x = b x).card ≤ 2 := by
  have h₁ := h.toIsBicycle.nonloops
  have h₂ := h.exact_excess
  have h₃ := card_filter_add_card_filter_not (s := B) (fun x ↦ a x = b x)
  change (B.filter fun x ↦ a x = b x).card + (B.filter fun x ↦ a x ≠ b x).card = B.card at h₃
  omega

end Graph

/-- Small primes charged by the loops of a bicycle. -/
def loopSupport (a b : ℕ → ℕ) (U : ℕ) (B : Finset ℕ) :=
  (B.filter fun x ↦ a x = b x).biUnion fun x ↦ x.primeFactors ∩ Nat.primesLE U

variable {a b : ℕ → ℕ} {n U x p q r : ℕ} {A B : Finset ℕ} {T : Finset (Finset ℕ)}

lemma loopSupport_subset : loopSupport a b U B ⊆ Nat.primesLE U :=
  biUnion_subset.mpr fun _ _ ↦ inter_subset_right

private lemma product_union_small (U : ℕ) (S : Finset ℕ) :
    (∏ p ∈ S.biUnion (fun x ↦ x.primeFactors ∩ Nat.primesLE U), p) ≤
      ∏ x ∈ S, ∏ p ∈ x.primeFactors ∩ Nat.primesLE U, p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [biUnion_insert, prod_insert hx]
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    rw [← prod_union_inter]
    apply Nat.le_mul_of_pos_right
    exact prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE (mem_inter.mp (mem_inter.mp hp).1).2).pos

/-- Charging the two loops separately only overcounts common primes. -/
theorem MiddleGraph.loop_prod (G : MiddleGraph A n U a b) (hB : B ⊆ A)
    (h : MinimalBicycle a b B) : (∏ p ∈ loopSupport a b U B, p) ≤ (n / (U+1)) ^ 2 := by
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_lt_of_lt h.excess)
  have he : a x ∈ x.primeFactors \ Nat.primesLE U := by
    rw [G.eq x (hB hx)]
    exact mem_insert_self ..
  obtain ⟨he, hlarge⟩ := mem_sdiff.mp he
  have hU : U < a x := lt_of_not_ge fun hu ↦ hlarge
    (Nat.mem_primesLE.mpr ⟨hu, Nat.prime_of_mem_primeFactors he⟩)
  have hd : 1 ≤ n / (U+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos U)).mpr
    (by rw [one_mul]; exact hU.trans_le ((Nat.le_of_mem_primeFactors he).trans
      (mem_Icc.mp (G.bound (hB hx))).2))
  refine (product_union_small U _).trans ?_
  calc
    _ ≤ ∏ _x ∈ B.filter (fun x ↦ a x = b x), n / (U+1) :=
      prod_le_prod fun i hi ↦ G.terminal i (hB (mem_filter.mp hi).1) (mem_filter.mp hi).2
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right hd h.loops

private lemma terminal_pair (G : MiddleGraph A n U a b)
    (hx : x ∈ A) (he : a x = b x)
    (hp : p ∈ x.primeFactors ∩ Nat.primesLE U)
    (hq : q ∈ x.primeFactors ∩ Nat.primesLE U) (hne : p ≠ q) :
    p * q ≤ n / (U+1) := by
  have hd := prod_dvd_prod_of_subset {p, q} (x.primeFactors ∩ Nat.primesLE U) id
    (insert_subset hp (singleton_subset_iff.mpr hq))
  simp only [prod_insert (by simpa using hne : p ∉ ({q} : Finset ℕ)), prod_singleton, id_eq] at hd
  have hpos : 0 < ∏ i ∈ x.primeFactors ∩ Nat.primesLE U, i :=
    prod_pos fun i hi ↦ (Nat.prime_of_mem_primesLE (mem_inter.mp hi).2).pos
  exact (Nat.le_of_dvd hpos hd).trans (G.terminal x hx he)

/-- Among three small primes, two have to come from the same loop. -/
theorem MiddleGraph.loop_pair (G : MiddleGraph A n U a b) (hB : B ⊆ A)
    (h : MinimalBicycle a b B) (hp : p ∈ loopSupport a b U B)
    (hq : q ∈ loopSupport a b U B) (hr : r ∈ loopSupport a b U B)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    p * q ≤ n / (U+1) ∨ p * r ≤ n / (U+1) ∨ q * r ≤ n / (U+1) := by
  obtain ⟨x, hx, hp⟩ := mem_biUnion.mp hp
  obtain ⟨y, hy, hq⟩ := mem_biUnion.mp hq
  obtain ⟨z, hz, hr⟩ := mem_biUnion.mp hr
  by_cases hxy : x = y
  · subst y
    exact Or.inl (terminal_pair G (hB (mem_filter.mp hx).1) (mem_filter.mp hx).2 hp hq hpq)
  by_cases hxz : x = z
  · subst z
    exact Or.inr (Or.inl (terminal_pair G (hB (mem_filter.mp hx).1) (mem_filter.mp hx).2 hp hr hpr))
  by_cases hyz : y = z
  · subst z
    exact Or.inr (Or.inr (terminal_pair G (hB (mem_filter.mp hy).1) (mem_filter.mp hy).2 hq hr hqr))
  exact (h.loops.not_gt (two_lt_card.mpr ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩)).elim

/-- All large primes are vertices. The ordinary edges can only contribute
additional primes from the common reservoir up to n / U². -/
theorem MiddleGraph.lift_loops (G : MiddleGraph A n U a b) (hT : ∀ B ∈ T, B ⊆ A)
    (hs : (vertices a b (T.biUnion id)).card + T.card ≤ (T.biUnion id).card) :
    ((T.biUnion id).biUnion Nat.primeFactors).card + T.card ≤
      (T.biUnion id).card + (T.biUnion (loopSupport a b U)).card + n / U ^ 2 := by
  let X := T.biUnion id
  let Y := T.biUnion (loopSupport a b U)
  have he : X.biUnion Nat.primeFactors ⊆ vertices a b X ∪ Y ∪ Nat.primesLE (n / U ^ 2) := by
    intro p hp
    obtain ⟨x, hx, hp⟩ := mem_biUnion.mp hp
    obtain ⟨B, hB, hxb⟩ := mem_biUnion.mp hx
    have hxa := hT B hB hxb
    by_cases hsmall : p ∈ Nat.primesLE U
    · by_cases hab : a x = b x
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨B, hB, mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hxb, hab⟩, mem_inter.mpr ⟨hp, hsmall⟩⟩⟩))
      exact mem_union_right _ (G.ordinary x hxa hab (mem_inter.mpr ⟨hp, hsmall⟩))
    · have hlarge := mem_sdiff.mpr ⟨hp, hsmall⟩
      rw [G.eq x hxa, mem_insert, mem_singleton] at hlarge
      exact mem_union_left _ (mem_union_left _
        ((mem_vertices a b).mpr ⟨x, hx, hlarge.imp Eq.symm Eq.symm⟩))
  have hcard : (Nat.primesLE (n / U ^ 2)).card ≤ n / U ^ 2 := by
    have hsub : Nat.primesLE (n / U ^ 2) ⊆ Icc 1 (n / U ^ 2) :=
      fun _ hp ↦ mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have bound := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) hcard))
  change (vertices a b X).card + T.card ≤ X.card at hs
  change (X.biUnion Nat.primeFactors).card + T.card ≤ X.card + Y.card + n / U ^ 2
  omega

variable {θ η R : ℝ} {C : Finset (Finset ℕ)}

private lemma terminal_scale (hn : 2 ≤ n) (hU : U = ⌊(n : ℝ) ^ (θ - η)⌋₊) :
    ((n / (U + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - θ + η) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hn' (θ - η))).mp
  rw [← Real.rpow_add hn', show 1 - θ + η + (θ - η) = 1 by ring, Real.rpow_one]
  have h : (n : ℝ) ^ (θ - η) ≤ ((U+1 : ℕ) : ℝ) := by
    rw [hU, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast Nat.div_mul_le_self n (U + 1)

/-- The three simultaneous input bounds for thinning a collection of
bicycles as labels with at most two terminal supports each. -/
theorem MiddleGraph.loop_inputs (G : MiddleGraph A n U a b) (H : Collection a b A C R)
    (hn : 2 ≤ n) (hU : U = ⌊(n : ℝ) ^ (θ - η)⌋₊) :
    (∀ i ∈ C, ∀ z ∈ loopSupport a b U i, 1 ≤ z ∧ (z : ℝ) ≤ (n : ℝ) ^ (θ - η)) ∧
    (∀ i ∈ C, ((∏ z ∈ loopSupport a b U i, z : ℕ) : ℝ) ≤ ((n : ℝ) ^ (1 - θ + η)) ^ 2) ∧
    (∀ i ∈ C, ∀ z ∈ loopSupport a b U i, ∀ w ∈ loopSupport a b U i,
      ∀ p ∈ loopSupport a b U i, z ≠ w → z ≠ p → w ≠ p →
      (z : ℝ) * w ≤ (n : ℝ) ^ (1 - θ + η) ∨ (z : ℝ) * p ≤ (n : ℝ) ^ (1 - θ + η) ∨
        (w : ℝ) * p ≤ (n : ℝ) ^ (1 - θ + η)) := by
  have hscale := terminal_scale hn hU
  refine ⟨?_, ?_, ?_⟩
  · intro i _ z hz
    obtain ⟨hz', hp⟩ := Nat.mem_primesLE.mp (loopSupport_subset hz)
    refine ⟨hp.pos, (Nat.cast_le.mpr hz').trans ?_⟩
    rw [hU]
    exact Nat.floor_le (by positivity)
  · intro i hi
    have h := (Nat.cast_le (α := ℝ)).mpr (G.loop_prod (H.sub i hi) (H.minimal i hi))
    rw [Nat.cast_pow] at h
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hscale _)
  · intro i hi z hz w hw p hp hzw hzp hwp
    have he (u v : ℕ) (h : u * v ≤ n / (U + 1)) :
        (u : ℝ) * v ≤ (n : ℝ) ^ (1 - θ + η) := by
      rw [← Nat.cast_mul]
      exact (Nat.cast_le.mpr h).trans hscale
    exact (G.loop_pair (H.sub i hi) (H.minimal i hi) hz hw hp hzw hzp hwp).imp
      (he z w) (Or.imp (he z p) (he w p))

/-- Lift a thinned subcollection, charging the common nonloop reservoir
only once. -/
theorem MiddleGraph.lift_collection (G : MiddleGraph A n U a b) (H : Collection a b A C R)
    (ht : T ⊆ C) {s : ℕ} (hgain : (T.biUnion (loopSupport a b U)).card + s ≤ T.card) :
    ((T.biUnion id).biUnion Nat.primeFactors).card + s ≤ (T.biUnion id).card + n / U ^ 2 := by
  have h := G.lift_loops (fun B hB ↦ H.sub B (ht hB)) (H.surplus T ht)
  omega

open Filter in
/-- Thinning and lifting in one step. The cost in original integers is
bounded by the thinned label count times the maximum bicycle size. -/
theorem thin_bicycles {d e : ℝ} (hθ : θ ≤ 1 / 2) (hη : 0 < η)
    (hd : terminal θ + 2 * η ≤ d) (hd' : d ≤ θ - η) (he : d < e) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Finset ℕ} {a b : ℕ → ℕ} {U : ℕ}
      {C : Finset (Finset ℕ)} {R : ℝ}, U = ⌊(n : ℝ) ^ (θ - η)⌋₊ →
      MiddleGraph A n U a b → Collection a b A C R → (n : ℝ) ^ θ ≤ C.card →
      ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + ⌊(n : ℝ) ^ d⌋₊ ≤ X.card + n / U ^ 2 ∧
        (X.card : ℝ) ≤ (n : ℝ) ^ e * R := by
  filter_upwards [eventually_ge_atTop 2,
    direct_terminal (ι := Finset ℕ) hθ hη hd hd' he] with n hn hthin
  intro A a b U C R hU G H hC
  obtain ⟨hp, hprod, hpair⟩ := G.loop_inputs H hn hU
  obtain ⟨T, ht, hg, hs⟩ := hthin C (loopSupport a b U) hC hp hprod hpair
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨B,hB⟩ := card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn' θ).trans_le hC))
  have hr := (Nat.cast_nonneg (α := ℝ) B.card).trans (H.size _ hB)
  obtain ⟨hsub,hcard⟩ := H.total ht
  exact ⟨_, hsub, G.lift_collection H ht hg, hcard.trans (mul_le_mul_of_nonneg_right hs hr)⟩

end KiwiLean.P16a
