module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Wave 39.8: local degree budget. This is not the complete degree-profile certificate. -/
namespace KiwiLean.Wave39_8

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adjacent vertices on a length-two path are allowed, but two distinct endpoints
cannot have two distinct common neighbors. -/
def UniqueCommon : Prop :=
  ∀ ⦃v x u w⦄, v ≠ x → G.Adj v u → G.Adj u x → G.Adj v w → G.Adj w x → u = w

/-- Four distinct vertices cannot form a cycle, whether or not its diagonals are present. -/
def NoFourCycle : Prop :=
  ∀ ⦃v u x w : V⦄, v ≠ x → u ≠ w →
    G.Adj v u → G.Adj u x → G.Adj x w → G.Adj w v → False

omit [Fintype V] [DecidableRel G.Adj] in
theorem noFourCycle_iff_uniqueCommon : NoFourCycle G ↔ UniqueCommon G := by
  constructor
  · intro hn v x u w hvx hvu hux hvw hwx
    by_contra huw
    exact hn hvx huw hvu hux hwx.symm hvw.symm
  · intro h v u x w hvx huw hvu hux hxw hwv
    exact huw (h hvx hvu hux hwv.symm hxw.symm)

def secondBall (v : V) : Finset V :=
  (G.neighborFinset v).biUnion fun u => (G.neighborFinset u).erase v

theorem secondBall_subset (v : V) : secondBall G v ⊆ univ.erase v := by
  intro x hx
  obtain ⟨u, _, hu⟩ := mem_biUnion.mp hx
  exact mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_univ _⟩

theorem secondBall_card (h : UniqueCommon G) (v : V) :
    (secondBall G v).card = ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
  unfold secondBall
  rw [card_biUnion]
  · apply sum_congr rfl
    intro u hu
    have hu' : v ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v).2 ((G.mem_neighborFinset v u).1 hu).symm
    rw [card_erase_of_mem hu', SimpleGraph.card_neighborFinset_eq_degree]
  · intro u hu w hw hne
    refine disjoint_left.mpr fun x hxu hxw => hne (h (v := v) (x := x) ?_ ?_ ?_ ?_ ?_)
    · exact (mem_erase.mp hxu).1.symm
    · exact (G.mem_neighborFinset v u).1 hu
    · exact (G.mem_neighborFinset u x).1 (mem_erase.mp hxu).2
    · exact (G.mem_neighborFinset v w).1 hw
    · exact (G.mem_neighborFinset w x).1 (mem_erase.mp hxw).2

theorem local_capacity (h : UniqueCommon G) (v : V) :
    (∑ u ∈ G.neighborFinset v, (G.degree u - 1)) ≤ Fintype.card V - 1 := by
  rw [← secondBall_card G h]
  calc
    _ ≤ (univ.erase v).card := card_le_card (secondBall_subset G v)
    _ = _ := by simp

/-- An odd neighborhood has an isolated vertex in its induced graph. -/
theorem odd_neighborhood_isolate (h : UniqueCommon G) (v : V)
    (hodd : ¬ Even (G.degree v)) :
    ∃ x ∈ G.neighborFinset v, ∀ u ∈ G.neighborFinset v, ¬ G.Adj u x := by
  classical
  by_contra! hnone
  let C := (↑(G.neighborFinset v) : Set V)
  let K := G.induce C
  have one (x : C) : K.degree x = 1 := by
    obtain ⟨u, hu, hux⟩ := hnone x.val x.property
    let a : C := ⟨u, hu⟩
    rw [← K.card_neighborFinset_eq_degree, card_eq_one_iff_existsUnique]
    refine ⟨a, (K.mem_neighborFinset x a).2 hux.symm, ?_⟩
    intro b hb
    apply Subtype.ext
    have hvx : v ≠ x.val := ((G.mem_neighborFinset v x.val).1 x.property).ne
    exact h hvx ((G.mem_neighborFinset v b.val).1 b.property)
      ((K.mem_neighborFinset x b).1 hb).symm ((G.mem_neighborFinset v a.val).1 a.property) hux
  have hsum : ∑ x : C, K.degree x = G.degree v := by
    simp [one, C, G.card_neighborFinset_eq_degree]
  apply hodd
  rw [← hsum, K.sum_degrees_eq_twice_card_edges]
  exact ⟨K.edgeFinset.card, by omega⟩

theorem parity_local_capacity (h : UniqueCommon G) (v : V) :
    (∑ u ∈ G.neighborFinset v, (G.degree u - 1)) + (if Even (G.degree v) then 0 else 1)
      ≤ Fintype.card V - 1 := by
  by_cases he : Even (G.degree v)
  · simpa [he] using local_capacity G h v
  · obtain ⟨x, hx, hi⟩ := odd_neighborhood_isolate G h v he
    have hs : secondBall G v ⊂ univ.erase v := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨secondBall_subset G v, ?_⟩
      intro eq
      have hx' : x ∈ univ.erase v :=
        mem_erase.mpr ⟨((G.mem_neighborFinset v x).1 hx).ne.symm, mem_univ _⟩
      rw [← eq] at hx'
      obtain ⟨u, hu, hux⟩ := mem_biUnion.mp hx'
      exact hi u hu ((G.mem_neighborFinset u x).1 (mem_erase.mp hux).2)
    have hlt := card_lt_card hs
    rw [secondBall_card G h, card_erase_of_mem (mem_univ v), card_univ] at hlt
    simpa [he, Nat.succ_le_iff] using hlt

omit [DecidableEq V] in
theorem neighbor_sum_swap (f : V → ℕ) :
    (∑ v, ∑ u ∈ G.neighborFinset v, f u) = ∑ u, G.degree u * f u := by
  have eq_filter (v : V) : G.neighborFinset v = univ.filter (G.Adj v) := by
    ext x
    simp
  calc
    _ = ∑ v, ∑ u, if G.Adj v u then f u else 0 := by
      simp only [eq_filter, sum_filter]
    _ = ∑ u, ∑ v, if G.Adj v u then f u else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      have symm (v : V) : G.Adj v u ↔ G.Adj u v := ⟨fun h => h.symm, fun h => h.symm⟩
      simp_rw [symm]
      rw [← sum_filter, ← eq_filter]
      simp [SimpleGraph.card_neighborFinset_eq_degree]

theorem total_degree_budget (h : UniqueCommon G) :
    (∑ v, G.degree v * (G.degree v - 1)) + (∑ v, if Even (G.degree v) then 0 else 1)
      ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hs := sum_le_sum (s := (univ : Finset V))
    (fun v _ => parity_local_capacity G h v)
  rw [sum_add_distrib, neighbor_sum_swap] at hs
  simpa using hs

/-- The first numerical filter in the C++ certificate, for exactly 302 edges. -/
theorem defect_budget_302 (h : UniqueCommon G) (hn : Fintype.card V = 70)
    (he : G.edgeFinset.card = 302) :
    (∑ v, (((G.degree v : ℤ) - 8) * ((G.degree v : ℤ) - 9) +
      (if Even (G.degree v) then 0 else 1))) ≤ 206 := by
  let d (v : V) : ℕ := G.degree v
  let p (v : V) : ℕ := if Even (d v) then 0 else 1
  have hb : (∑ v, d v * (d v - 1)) + (∑ v, p v) ≤ 4830 := by
    simpa [d, p, hn] using total_degree_budget G h
  have hs : (∑ v, d v) = 604 := by
    simpa [d, he] using G.sum_degrees_eq_twice_card_edges
  have hbz : (∑ v : V, (↑(d v * (d v - 1)) : ℤ)) + (∑ v : V, (↑(p v) : ℤ)) ≤ 4830 := by
    exact_mod_cast hb
  have hsz : (∑ v : V, (↑(d v) : ℤ)) = 604 := by exact_mod_cast hs
  have term (v : V) :
      ((d v : ℤ) - 8) * ((d v : ℤ) - 9) =
        (↑(d v * (d v - 1)) : ℤ) - 16 * (d v : ℤ) + 72 := by
    by_cases hz : d v = 0
    · norm_num [hz]
    · have hpos : 1 ≤ d v := by omega
      push_cast [Nat.cast_sub hpos]
      ring
  change (∑ v : V, (((d v : ℤ) - 8) * ((d v : ℤ) - 9) +
    (if Even (d v) then 0 else 1))) ≤ 206
  have pz (v : V) : (if Even (d v) then (0 : ℤ) else 1) = (p v : ℤ) := by
    by_cases hv : Even (d v) <;> simp [p, hv]
  simp_rw [term, pz, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul, hn]
  norm_num
  simp only [Nat.cast_mul] at hbz
  linarith only [hbz, hsz]

def oddFlag (v : V) : ℤ := if Even (G.degree v) then 0 else 1

/-- The equivalent signed local inequality used by the neighbor filters. -/
theorem signed_local_capacity (h : UniqueCommon G) (hn : Fintype.card V = 70) (v : V) :
    8 * (G.degree v : ℤ) - 69 + oddFlag G v ≤
      ∑ u ∈ G.neighborFinset v, (9 - (G.degree u : ℤ)) := by
  let S := G.neighborFinset v
  have cap := parity_local_capacity G h v
  rw [hn] at cap
  have cap' : (∑ u ∈ S, (↑(G.degree u - 1) : ℤ)) +
      ↑(if Even (G.degree v) then (0 : ℕ) else 1) ≤ 69 := by
    exact_mod_cast cap
  have castTerm (u) (hu : u ∈ S) :
      (↑(G.degree u - 1) : ℤ) = (G.degree u : ℤ) - 1 := by
    have hu' : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 ((G.mem_neighborFinset v u).1 hu).symm
    have hpos := Finset.card_pos.mpr ⟨v,hu'⟩
    rw [G.card_neighborFinset_eq_degree] at hpos
    exact Nat.cast_sub hpos
  have hc : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  have castFlag : (↑(if Even (G.degree v) then (0 : ℕ) else 1) : ℤ) = oddFlag G v := by
    unfold oddFlag
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl castTerm, castFlag, sum_sub_distrib] at cap'
  change _ ≤ ∑ u ∈ S, (9 - (G.degree u : ℤ))
  rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, hc] at cap' ⊢
  linarith

omit [DecidableEq V] in
theorem restricted_neighbor_weight (H : Finset V) (w : V → ℤ) :
    (∑ v ∈ H, ∑ u ∈ G.neighborFinset v, w u) ≤
      ∑ u, (G.degree u : ℤ) * max (w u) 0 := by
  classical
  have eq_filter (v : V) : G.neighborFinset v = univ.filter (G.Adj v) := by
    ext x
    simp
  calc
    _ = ∑ v ∈ H, ∑ u, if G.Adj v u then w u else 0 := by simp only [eq_filter,sum_filter]
    _ = ∑ u, ∑ v ∈ H, if G.Adj v u then w u else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      have symm (v : V) : G.Adj v u ↔ G.Adj u v := ⟨fun h => h.symm, fun h => h.symm⟩
      simp_rw [symm]
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      have hcard : (H.filter (G.Adj u)).card ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree, eq_filter]
        exact card_le_card (filter_subset_filter _ (subset_univ H))
      have hc : ((H.filter (G.Adj u)).card : ℤ) ≤ G.degree u := by exact_mod_cast hcard
      calc
        _ ≤ ((H.filter (G.Adj u)).card : ℤ) * max (w u) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Int.natCast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (le_max_right _ _)

/-- First preliminary neighbor filter, with positive-part notation for the supply. -/
theorem first_preliminary_filter (h : UniqueCommon G) (hn : Fintype.card V = 70) :
    (∑ v ∈ univ.filter (fun v => 9 ≤ G.degree v),
      (8 * (G.degree v : ℤ) - 69 + oddFlag G v)) ≤
        ∑ u, (G.degree u : ℤ) * max (9 - (G.degree u : ℤ)) 0 := by
  exact (sum_le_sum (s := univ.filter (fun v => 9 ≤ G.degree v))
    (fun v _ => signed_local_capacity G h hn v)).trans
    (restricted_neighbor_weight G _ (fun u => 9 - (G.degree u : ℤ)))

/-- Second preliminary neighbor filter. The bound subtracts one unit per
neighbor before applying the weighted capacity inequality. -/
theorem second_preliminary_filter (h : UniqueCommon G) (hn : Fintype.card V = 70) :
    (∑ v ∈ univ.filter (fun v => 10 ≤ G.degree v),
      (7 * (G.degree v : ℤ) - 69 + oddFlag G v)) ≤
        ∑ u, (G.degree u : ℤ) * max (8 - (G.degree u : ℤ)) 0 := by
  have local' (v : V) : 7 * (G.degree v : ℤ) - 69 + oddFlag G v ≤
      ∑ u ∈ G.neighborFinset v, (8 - (G.degree u : ℤ)) := by
    have hs := signed_local_capacity G h hn v
    have shift :
        (∑ u ∈ G.neighborFinset v, (9 - (G.degree u : ℤ))) =
          (∑ u ∈ G.neighborFinset v, (8 - (G.degree u : ℤ))) + G.degree v := by
      rw [← show (∑ u ∈ G.neighborFinset v, (1 : ℤ)) = (G.degree v : ℤ) by
           simp [G.card_neighborFinset_eq_degree], ← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      ring
    rw [shift] at hs
    linarith
  exact (sum_le_sum (s := univ.filter (fun v => 10 ≤ G.degree v))
    (fun v _ => local' v)).trans (restricted_neighbor_weight G _ (fun u => 8 - (G.degree u : ℤ)))

omit [Fintype V] [DecidableEq V] in
theorem card_distinctPairs (A : Finset V) :
    A.offDiag.card = A.card * (A.card - 1) := by
  rw [Finset.offDiag_card, Nat.mul_sub_one]

/-- Count ordered pairs in A with a common neighbor in B. Each pair is used at
most once, even when A and B intersect. -/
theorem ordered_pair_budget (h : UniqueCommon G) (A B : Finset V) :
    (∑ v ∈ B, (A ∩ G.neighborFinset v).card *
      ((A ∩ G.neighborFinset v).card - 1)) ≤ A.card * (A.card - 1) := by
  let sets (v : V) := (A ∩ G.neighborFinset v).offDiag
  have hu : B.biUnion sets ⊆ A.offDiag := by
    intro z hz
    obtain ⟨v, _, hmem⟩ := mem_biUnion.mp hz
    obtain ⟨x,y⟩ := z
    simp only [sets, mem_offDiag, mem_inter] at hmem ⊢
    exact ⟨hmem.1.1,hmem.2.1.1,hmem.2.2⟩
  have hd : (B : Set V).PairwiseDisjoint sets := by
    intro v _ w _ hne
    refine disjoint_left.mpr fun z hv hw => hne ?_
    obtain ⟨x,y⟩ := z
    simp only [sets, mem_offDiag, mem_inter] at hv hw
    exact h hv.2.2 ((G.mem_neighborFinset v x).1 hv.1.2).symm
      ((G.mem_neighborFinset v y).1 hv.2.1.2)
      ((G.mem_neighborFinset w x).1 hw.1.2).symm
      ((G.mem_neighborFinset w y).1 hw.2.1.2)
  have hc := card_le_card hu
  rw [card_biUnion hd, card_distinctPairs] at hc
  simpa only [sets, card_distinctPairs] using hc

/-- Integral supporting-line inequality for the balanced pair budget. -/
theorem integral_pair_support (z q : ℤ) :
    2 * q * z - q * (q+1) ≤ z * (z-1) := by
  have hh : 0 ≤ (z-q)*(z-q-1) := by
    by_cases hz : z ≤ q
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith

/-- At fixed total size, evenly distributed nonnegative integer degrees minimize
the pair-count sum. This is the lower-bound direction used by every cut screen. -/
theorem balanced_pair_lower {J : Type*} (B : Finset J) (x : J → ℤ) (q : ℤ) :
    2*q*(∑ v ∈ B, x v) - (B.card : ℤ)*q*(q+1) ≤
      ∑ v ∈ B, (x v)*(x v - 1) := by
  have hs := sum_le_sum (s := B) (fun v _ => integral_pair_support (x v) q)
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hs
  convert hs using 1
  ring

/-- Twice the code's minimum pair count for e neighbors split into t bins. -/
def balancedTwo (t e : ℕ) : ℤ :=
  let q : ℤ := (e / t : ℕ)
  2*q*(e : ℤ) - (t : ℤ)*q*(q+1)

/-- Exact correspondence to the quotient-and-remainder formula used in C++. -/
theorem balancedTwo_replay (t e : ℕ) :
    balancedTwo t e =
      (t : ℤ) * (e/t : ℕ) * ((e/t : ℕ) - (1 : ℤ)) +
        2 * (e%t : ℕ) * (e/t : ℕ) := by
  let q : ℤ := (e / t : ℕ)
  let r : ℤ := (e % t : ℕ)
  have he : (e : ℤ) = (t : ℤ)*q+r := by
    have h := (Nat.mod_add_div e t).symm
    dsimp [q,r]
    exact_mod_cast (h.trans (Nat.add_comm _ _))
  change 2*q*(e : ℤ) - (t : ℤ)*q*(q+1) =
    (t : ℤ)*q*(q-1) + 2*r*q
  calc
    _ = 2*q*((t : ℤ)*q+r)-(t : ℤ)*q*(q+1) := by rw [← he]
    _ = _ := by ring

/-- This lower bound works even if e is only a lower bound on the actual total,
as required by the first degree-cut screen. -/
theorem balancedTwo_lower {J : Type*} (B : Finset J) (x : J → ℤ) (e : ℕ)
    (he : (e : ℤ) ≤ ∑ v ∈ B, x v) :
    balancedTwo B.card e ≤ ∑ v ∈ B, (x v)*(x v - 1) := by
  let q : ℤ := (e / B.card : ℕ)
  have hq : 0 ≤ q := Int.natCast_nonneg _
  have bound := balanced_pair_lower B x q
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left he (by omega : 0 ≤ 2*q)) _).trans bound

def crossCount (H L : Finset V) : ℕ :=
  ∑ v ∈ H, (L ∩ G.neighborFinset v).card

theorem crossCount_indicator (H L : Finset V) :
    crossCount G H L = ∑ v ∈ H, ∑ u ∈ L, if G.Adj v u then 1 else 0 := by
  unfold crossCount
  apply sum_congr rfl
  intro v _
  rw [← sum_filter]
  have h : L.filter (G.Adj v) = L ∩ G.neighborFinset v := by ext x; simp
  simp [h]

theorem crossCount_comm (H L : Finset V) : crossCount G H L = crossCount G L H := by
  rw [crossCount_indicator, crossCount_indicator, sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have hs : G.Adj v u ↔ G.Adj u v := ⟨fun h => h.symm, fun h => h.symm⟩
  simp [hs]

theorem crossCount_degree (H L : Finset V) :
    crossCount G H L ≤ ∑ v ∈ H, G.degree v := by
  apply sum_le_sum
  intro v _
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card inter_subset_right

theorem crossCount_size (H L : Finset V) : crossCount G H L ≤ H.card * L.card := by
  calc
    _ ≤ ∑ _v ∈ H, L.card := sum_le_sum fun _ _ => card_le_card inter_subset_left
    _ = _ := by simp

/-- Count a low-to-high cut using the signed local capacity. The threshold on
the high group is deliberately arbitrary; the external screen can choose it. -/
theorem cut_lower (h : UniqueCommon G) (hn : Fintype.card V = 70) (a : ℕ) (H : Finset V) :
    (a : ℤ) * (∑ v ∈ H, (G.degree v : ℤ)) - 69 * (H.card : ℤ) +
      (∑ v ∈ H, oddFlag G v) -
        (∑ u, (G.degree u : ℤ) * max ((a : ℤ) - G.degree u) 0)
      ≤ (crossCount G H (univ.filter fun u => G.degree u ≤ a) : ℤ) := by
  let L : Finset V := univ.filter fun u => G.degree u ≤ a
  let w (u : V) : ℤ := max ((a : ℤ) - G.degree u) 0
  let flag (u : V) : ℤ := if u ∈ L then 1 else 0
  have item (v : V) :
      (a : ℤ) * (G.degree v : ℤ) - 69 + oddFlag G v ≤
        (∑ u ∈ G.neighborFinset v, flag u) + ∑ u ∈ G.neighborFinset v, w u := by
    have cap := signed_local_capacity G h hn v
    have upper (u : V) : 9 - (G.degree u : ℤ) ≤
        flag u + w u + (8-(a : ℤ)) := by
      by_cases hl : G.degree u ≤ a
      · have hz : (G.degree u : ℤ) ≤ a := by exact_mod_cast hl
        simp [flag,L,w,hl]
        omega
      · have hz : (a : ℤ) < G.degree u := by exact_mod_cast (Nat.lt_of_not_ge hl)
        simp [flag,L,w,hl,max_eq_right (sub_nonpos.mpr hz.le)]
        omega
    have hs := sum_le_sum (s := G.neighborFinset v) (fun u _ => upper u)
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] at hs
    linarith
  have sumEntry (v : V) :
      (∑ u ∈ G.neighborFinset v, flag u) = ((L ∩ G.neighborFinset v).card : ℤ) := by
    have filt : (G.neighborFinset v).filter (fun u => u ∈ L) = L ∩ G.neighborFinset v := by
      ext u
      simp [and_comm]
    simp only [flag, ← sum_filter, filt, sum_const, nsmul_eq_mul, mul_one]
  have summed := sum_le_sum (s := H) (fun v _ => item v)
  simp_rw [sumEntry, sum_add_distrib] at summed
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at summed
  have supplies := restricted_neighbor_weight G H w
  have wmax (u : V) : max (w u) 0 = w u := max_eq_left (le_max_right _ _)
  simp_rw [wmax] at supplies
  have hc : (crossCount G H L : ℤ) = ∑ v ∈ H, ((L ∩ G.neighborFinset v).card : ℤ) := by
    unfold crossCount
    push_cast
    rfl
  rw [← hc] at summed
  change _ ≤ (crossCount G H L : ℤ)
  change (a : ℤ)*(∑ v ∈ H, (G.degree v : ℤ)) - 69*(H.card : ℤ) +
    (∑ v ∈ H, oddFlag G v) - (∑ u, (G.degree u : ℤ)*w u) ≤ _ 
  linarith

theorem nat_pairs_twice (k : ℕ) : (↑(k * (k-1)) : ℤ) = (k : ℤ) * ((k : ℤ)-1) := by
  by_cases hk : k = 0
  · simp [hk]
  · have hpos : 1 ≤ k := by omega
    simp [Nat.cast_sub hpos]

/-- Every proposed lower bound on the cross count must pass the two-sided
balanced pair test. Swap the groups to get the converse directional screen. -/
theorem cross_pair_filter (h : UniqueCommon G) (H L : Finset V) (e : ℕ)
    (he : e ≤ crossCount G H L) :
    balancedTwo H.card e ≤ (L.card : ℤ)*((L.card : ℤ)-1) := by
  let counts (v : V) : ℤ := ((L ∩ G.neighborFinset v).card : ℤ)
  have he' : (e : ℤ) ≤ ∑ v ∈ H, counts v := by
    unfold counts
    exact_mod_cast he
  have hs := balancedTwo_lower H counts e he'
  have hb := ordered_pair_budget G h L H
  have hb' : (∑ v ∈ H, (↑((L ∩ G.neighborFinset v).card *
      ((L ∩ G.neighborFinset v).card - 1)) : ℤ))
      ≤ (↑(L.card * (L.card-1)) : ℤ) := by exact_mod_cast hb
  simp_rw [nat_pairs_twice] at hb'
  exact hs.trans hb'

theorem crossCount_union_right (A B C : Finset V) (hd : Disjoint B C) :
    crossCount G A (B ∪ C) = crossCount G A B + crossCount G A C := by
  rw [crossCount_comm G A (B ∪ C), crossCount_comm G A B, crossCount_comm G A C]
  exact sum_union hd

theorem crossCount_univ (A : Finset V) :
    crossCount G A univ = ∑ v ∈ A, G.degree v := by
  unfold crossCount
  simp [SimpleGraph.card_neighborFinset_eq_degree]

theorem internal_even (A : Finset V) : Even (crossCount G A A) := by
  classical
  let S := (↑A : Set V)
  let K := G.induce S
  have he (v : S) : (A ∩ G.neighborFinset v.val).card = K.degree v := by
    have hm : (K.neighborFinset v).map (Function.Embedding.subtype (· ∈ S)) =
        A ∩ G.neighborFinset v.val := by
      ext x
      simp [K,S,and_comm]
    rw [← hm, card_map, K.card_neighborFinset_eq_degree]
  have ht : crossCount G A A = ∑ v : S, K.degree v := by
    unfold crossCount
    rw [← sum_attach A]
    change (∑ v : S, (A ∩ G.neighborFinset v.val).card) = _
    simp_rw [he]
  rw [ht, K.sum_degrees_eq_twice_card_edges]
  exact ⟨K.edgeFinset.card, by omega⟩

theorem split_pair_filter (h : UniqueCommon G) (A B C : Finset V) (hd : Disjoint B C) :
    balancedTwo B.card (crossCount G B A) + balancedTwo C.card (crossCount G C A) ≤
      (A.card : ℤ)*((A.card : ℤ)-1) := by
  let x (v : V) : ℤ := ((A ∩ G.neighborFinset v).card : ℤ)
  have he (D : Finset V) : (crossCount G D A : ℤ) ≤ ∑ v ∈ D, x v := by
    unfold crossCount x
    push_cast
    exact le_rfl
  have hb (D : Finset V) : balancedTwo D.card (crossCount G D A) ≤
      ∑ v ∈ D, x v * (x v - 1) := balancedTwo_lower D x _ (he D)
  have hp := ordered_pair_budget G h A (B ∪ C)
  have hz : (∑ v ∈ B ∪ C, (↑((A ∩ G.neighborFinset v).card *
       ((A ∩ G.neighborFinset v).card-1)) : ℤ)) ≤ (↑(A.card*(A.card-1)) : ℤ) := by
    exact_mod_cast hp
  simp_rw [nat_pairs_twice] at hz
  change (∑ v ∈ B ∪ C, x v * (x v - 1)) ≤ _ at hz
  rw [sum_union hd] at hz
  exact (add_le_add (hb B) (hb C)).trans hz

theorem internal_degree_le (A : Finset V) :
    crossCount G A A ≤ A.card * (A.card - 1) := by
  calc
    _ ≤ ∑ v ∈ A, (A.card - 1) := by
      apply sum_le_sum
      intro v hv
      rw [← card_erase_of_mem hv]
      apply card_le_card
      intro u hu
      obtain ⟨hu₁,hu₂⟩ := mem_inter.mp hu
      exact mem_erase.mpr ⟨((G.mem_neighborFinset v u).1 hu₂).ne.symm,hu₁⟩
    _ = _ := by simp

/-- All complementary-cut tests involving the exact cross count. The lower
bound from degree thresholds is supplied separately by cut_lower. -/
theorem partition_cut_filters (h : UniqueCommon G) (H L : Finset V)
    (hd : Disjoint H L) (hu : H ∪ L = univ) :
    let e := crossCount G H L
    let DH := ∑ v ∈ H, G.degree v
    let DL := ∑ v ∈ L, G.degree v
    e ≤ DH ∧ e ≤ DL ∧ e ≤ H.card * L.card ∧
    DH - e ≤ H.card * (H.card - 1) ∧ DL - e ≤ L.card * (L.card - 1) ∧
    e % 2 = DH % 2 ∧
    balancedTwo H.card (DH-e) + balancedTwo L.card e ≤ (H.card : ℤ)*((H.card : ℤ)-1) ∧
    balancedTwo L.card (DL-e) + balancedTwo H.card e ≤ (L.card : ℤ)*((L.card : ℤ)-1) := by
  dsimp only
  have ec := crossCount_comm G H L
  have hH := crossCount_union_right G H H L hd
  have hL := crossCount_union_right G L L H hd.symm
  rw [hu, crossCount_univ] at hH
  rw [Finset.union_comm L H, hu, crossCount_univ, ← ec] at hL
  have intH : (∑ v ∈ H, G.degree v) - crossCount G H L = crossCount G H H := by omega
  have intL : (∑ v ∈ L, G.degree v) - crossCount G H L = crossCount G L L := by omega
  refine ⟨crossCount_degree G H L, by rw [ec]; exact crossCount_degree G L H,
    crossCount_size G H L, ?_, ?_, ?_, ?_, ?_⟩
  · rw [intH]
    exact internal_degree_le G H
  · rw [intL]
    exact internal_degree_le G L
  · obtain ⟨k,hk⟩ := internal_even G H
    omega
  · rw [intH, ec]
    exact split_pair_filter G h H H L hd
  · rw [intL]
    exact split_pair_filter G h L L H hd.symm

section ProfileCertificate

abbrev Vertices70 := Fin 70
abbrev Profile := Vertices70 → ℕ

def low (d : Profile) (a : ℕ) := Finset.univ.filter fun v => d v ≤ a
def high (d : Profile) (j : ℕ) := Finset.univ.filter fun v => j ≤ d v
def degreeTotal (d : Profile) (H : Finset Vertices70) := ∑ v ∈ H, d v
def parity (m : ℕ) : ℤ := if Even m then 0 else 1

def cutDemand (d : Profile) (a : ℕ) (H : Finset Vertices70) : ℤ :=
  (a : ℤ) * (∑ v ∈ H, (d v : ℤ)) - 69 * (H.card : ℤ) +
    (∑ v ∈ H, parity (d v)) - ∑ v, (d v : ℤ)*max ((a : ℤ)-d v) 0

/-- Finite premise discharged by the original C++ profile enumeration, written
with sums over vertices instead of degree multiplicities. -/
structure Survives (d : Profile) : Prop where
  range : ∀ v, d v < 70
  sum : (∑ v, d v) = 604
  defect : (∑ v, (((d v : ℤ)-8)*((d v : ℤ)-9) + parity (d v))) ≤ 206
  firstBudget :
    (∑ v ∈ high d 9, (8*(d v : ℤ)-69+parity (d v))) ≤
      ∑ v, (d v : ℤ)*max (9-(d v : ℤ)) 0
  secondBudget :
    (∑ v ∈ high d 10, (7*(d v : ℤ)-69+parity (d v))) ≤
      ∑ v, (d v : ℤ)*max (8-(d v : ℤ)) 0
  disjointCut : ∀ (a j : ℕ), 1 ≤ a → a < 15 → max (a+1) (69/a+1) ≤ j → j < 17 →
    let L := low d a
    let H := high d j
    let e := (cutDemand d a H).toNat
    L.Nonempty → H.Nonempty →
    e ≤ min (degreeTotal d H) (degreeTotal d L) ∧
      balancedTwo H.card e ≤ (L.card : ℤ)*((L.card : ℤ)-1) ∧
      balancedTwo L.card e ≤ (H.card : ℤ)*((H.card : ℤ)-1)
  complementCut : ∀ (a : ℕ), 1 ≤ a → a < 16 →
    let L := low d a
    let H := high d (a+1)
    let DH := degreeTotal d H
    let DL := degreeTotal d L
    L.Nonempty → H.Nonempty →
    ∃ e : ℕ, (cutDemand d a H).toNat ≤ e ∧
      DL - L.card*(L.card-1) ≤ e ∧ DH - H.card*(H.card-1) ≤ e ∧
      e ≤ DH ∧ e ≤ DL ∧ e ≤ H.card*L.card ∧ e%2 = DH%2 ∧
      balancedTwo H.card (DH-e) + balancedTwo L.card e ≤
        (H.card : ℤ)*((H.card : ℤ)-1) ∧
      balancedTwo L.card (DL-e) + balancedTwo H.card e ≤
        (L.card : ℤ)*((L.card : ℤ)-1)

set_option maxHeartbeats 3000000 in
/-- An actual C4-free graph at 302 edges passes every screen of the enumerator. -/
theorem graph_survives (G : SimpleGraph Vertices70) [DecidableRel G.Adj]
    (h : UniqueCommon G) (he : G.edgeFinset.card = 302) : Survives (fun v => G.degree v) := by
  have hn : Fintype.card Vertices70 = 70 := by simp
  refine ⟨?_,?_,defect_budget_302 G h hn he,first_preliminary_filter G h hn,
    second_preliminary_filter G h hn,?_,?_⟩
  · intro v
    simpa [hn] using G.degree_lt_card_verts v
  · simpa [he] using G.sum_degrees_eq_twice_card_edges
  · intro a j _ _ _ _
    dsimp only
    intro _ _
    let H := high (fun v => G.degree v) j
    let L := low (fun v => G.degree v) a
    let e₀ := (cutDemand (fun v => G.degree v) a H).toNat
    have e_ok : e₀ ≤ crossCount G H L := Int.toNat_le.mpr (cut_lower G h hn a H)
    have e_flip : e₀ ≤ crossCount G L H := by simpa only [crossCount_comm G L H] using e_ok
    refine ⟨le_min (e_ok.trans (crossCount_degree G H L))
      (e_flip.trans (crossCount_degree G L H)),cross_pair_filter G h H L e₀ e_ok,
      cross_pair_filter G h L H e₀ e_flip⟩
  · intro a _ _
    dsimp only
    intro _ _
    let H := high (fun v => G.degree v) (a+1)
    let L := low (fun v => G.degree v) a
    have hd : Disjoint H L := by
      refine Finset.disjoint_left.mpr fun v hH hL => ?_
      have hH' : a+1 ≤ G.degree v := (mem_filter.mp hH).2
      have hL' : G.degree v ≤ a := (mem_filter.mp hL).2
      omega
    have hu : H ∪ L = univ := by
      ext v
      simp only [H,L,low,high,mem_union,mem_filter,mem_univ,true_and,iff_true]
      omega
    let e := crossCount G H L
    have he₀ : (cutDemand (fun v => G.degree v) a H).toNat ≤ e := Int.toNat_le.mpr (cut_lower G h hn a H)
    obtain ⟨eH,eL,eN,cH,cL,hp,bH,bL⟩ := partition_cut_filters G h H L hd hu
    have loL : (∑ v ∈ L, G.degree v) - L.card*(L.card-1) ≤ e := by
      change (∑ v ∈ L, G.degree v) - L.card*(L.card-1) ≤ crossCount G H L
      omega
    have loH : (∑ v ∈ H, G.degree v) - H.card*(H.card-1) ≤ e := by
      change (∑ v ∈ H, G.degree v) - H.card*(H.card-1) ≤ crossCount G H L
      omega
    exact ⟨e,he₀,loL,loH,eH,eL,eN,hp,bH,bL⟩

/-- Exact-order obstruction conditional on the zero-survivor replay. -/
theorem no_graph_302_of_certificate (cert : ¬ ∃ d : Profile, Survives d)
    (G : SimpleGraph Vertices70) [DecidableRel G.Adj] (h : NoFourCycle G) :
    G.edgeFinset.card ≠ 302 :=
  fun he => cert ⟨_, graph_survives G ((noFourCycle_iff_uniqueCommon G).mp h) he⟩

/-- The novel upper bound of Wave 39.8. The only external premise is the exact
finite degree-profile obstruction. -/
theorem c4_free_edge_upper_of_certificate (cert : ¬ ∃ d : Profile, Survives d)
    (G : SimpleGraph Vertices70) [DecidableRel G.Adj] (h : NoFourCycle G) :
    G.edgeFinset.card ≤ 301 := by
  classical
  by_contra! hlarge
  obtain ⟨es,hes,hec⟩ := Finset.exists_subset_card_eq (show 302 ≤ G.edgeFinset.card by omega)
  let K := SimpleGraph.fromEdgeSet (↑es : Set (Sym2 Vertices70))
  let _ : DecidableRel K.Adj := Classical.decRel _
  have sub : (↑es : Set (Sym2 Vertices70)) ⊆ G.edgeSet := by
    intro x hx
    exact G.mem_edgeFinset.mp (hes hx)
  have hk : K ≤ G := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet]
    change (SimpleGraph.fromEdgeSet (↑es : Set (Sym2 Vertices70))).edgeSet ⊆ G.edgeSet
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset.trans sub
  have hd : Disjoint (↑es : Set (Sym2 Vertices70)) Sym2.diagSet := by
    refine Set.disjoint_left.mpr fun x hx hd => ?_
    exact (G.not_isDiag_of_mem_edgeSet (sub hx)) hd
  have he : K.edgeSet = (↑es : Set (Sym2 Vertices70)) := by
    change (SimpleGraph.fromEdgeSet (↑es : Set (Sym2 Vertices70))).edgeSet = _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun hdiag => (Set.disjoint_left.mp hd) hx hdiag⟩⟩
  have he' : @SimpleGraph.edgeFinset _ K K.fintypeEdgeSet = es := by
    ext x
    exact (@SimpleGraph.mem_edgeFinset _ K x K.fintypeEdgeSet).trans (by rw [he]; rfl)
  have hK : NoFourCycle K := fun _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ =>
    h h₁ h₂ (hk h₃) (hk h₄) (hk h₅) (hk h₆)
  exact no_graph_302_of_certificate cert K hK ((congrArg Finset.card he').trans hec)

end ProfileCertificate

#print axioms local_capacity
#print axioms parity_local_capacity
#print axioms total_degree_budget
#print axioms defect_budget_302
#print axioms first_preliminary_filter
#print axioms second_preliminary_filter
#print axioms ordered_pair_budget
#print axioms balanced_pair_lower
#print axioms balancedTwo_lower
#print axioms cut_lower
#print axioms cross_pair_filter
#print axioms partition_cut_filters
#print axioms no_graph_302_of_certificate
#print axioms c4_free_edge_upper_of_certificate

end KiwiLean.Wave39_8
